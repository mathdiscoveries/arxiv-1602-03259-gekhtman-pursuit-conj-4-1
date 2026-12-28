/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Cyclic Geodesic Pursuit on a Smooth Warped 3-Torus

Single source of truth for the smooth warped-product Riemannian metric
`g = dx² + dy² + a(x, y)² dz²` on the compact 3-torus `T³ = (ℝ / 2πℤ)³`,
curve lengths, Riemannian distance `t3Dist`, unique shortest geodesic segments,
closed geodesics, Gekhtman's cyclic geodesic pursuit system (eq. (2)), concatenated
pursuit loops `pursuitLoop`, convergence modulo domain rotations (eq. (3)),
and the explicit smooth warping function `gekhtmanWarp`. Shared verbatim with `Challenge.lean`.
-/

@[expose] public section

namespace GekhtmanPursuit

open MeasureTheory Filter Topology

/-- Coordinates `(x, y)` on the base 2-torus lift `ℝ²`. -/
abbrev BasePoint : Type := ℝ × ℝ

/-- Coordinates `(x, y, z)` in the universal cover `ℝ³` of the 3-torus.
Deck shifts are handled explicitly. -/
abbrev T3Point : Type := ℝ × ℝ × ℝ

/-- Lattice deck translation `(x, y, z) ↦ (x + 2π k₁, y + 2π k₂, z + 2π k₃)` on `ℝ³`. -/
noncomputable def t3Shift (p : T3Point) (k : ℤ × ℤ × ℤ) : T3Point :=
  (p.1 + 2 * Real.pi * (k.1 : ℝ),
   p.2.1 + 2 * Real.pi * (k.2.1 : ℝ),
   p.2.2 + 2 * Real.pi * (k.2.2 : ℝ))

/-- Smooth (`C^∞`) warped-product Riemannian metric `dx² + dy² + warp(x, y)² dz²` on
the compact 3-torus `T³ = (ℝ / 2πℤ)³`. -/
structure WarpedMetric where
  warp : BasePoint → ℝ
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) warp
  periodic_x : ∀ x y : ℝ, warp (x + 2 * Real.pi, y) = warp (x, y)
  periodic_y : ∀ x y : ℝ, warp (x, y + 2 * Real.pi) = warp (x, y)
  pos : ∀ b : BasePoint, 0 < warp b

/-- Squared Riemannian norm `g_p(v, v) = v_x² + v_y² + a(x, y)² v_z²`. -/
def gNormSq (M : WarpedMetric) (p v : T3Point) : ℝ :=
  v.1 ^ 2 + v.2.1 ^ 2 + (M.warp (p.1, p.2.1)) ^ 2 * v.2.2 ^ 2

/-- Riemannian norm `‖v‖_g = √(g_p(v, v))`. -/
noncomputable def gNorm (M : WarpedMetric) (p v : T3Point) : ℝ :=
  Real.sqrt (gNormSq M p v)

/-- A `C¹` curve `γ : ℝ → T3Point` on the unit parameter interval `[0, 1]`. -/
def IsC1Curve (γ : ℝ → T3Point) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ s) s) ∧
    ContinuousOn (deriv γ) (Set.Icc (0 : ℝ) 1)

/-- Riemannian length `∫₀¹ ‖γ'(s)‖_g ds` of a curve on `[0, 1]`. -/
noncomputable def curveLength (M : WarpedMetric) (γ : ℝ → T3Point) : ℝ :=
  ∫ s in (0 : ℝ)..1, gNorm M (γ s) (deriv γ s)

/-- Constant-speed parametrization predicate `‖γ'(s)‖_g = L` for all `s ∈ [0, 1]`. -/
def IsConstSpeed (M : WarpedMetric) (γ : ℝ → T3Point) (L : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, gNorm M (γ s) (deriv γ s) = L

/-- A minimizing constant-speed geodesic segment on `(T³, M)` from `p` to `q`. -/
def IsShortestGeodesic (M : WarpedMetric) (p q : T3Point) (γ : ℝ → T3Point) : Prop :=
  IsC1Curve γ ∧
  γ 0 = p ∧
  (∃ k₀ : ℤ × ℤ × ℤ, γ 1 = t3Shift q k₀) ∧
  IsConstSpeed M γ (curveLength M γ) ∧
  ∀ (η : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
    IsC1Curve η → η 0 = p → η 1 = t3Shift q k → curveLength M γ ≤ curveLength M η

/-- Uniqueness of the minimizing constant-speed geodesic segment on `(T³, M)` from `p` to `q`. -/
def IsUniqueShortestGeodesic (M : WarpedMetric) (p q : T3Point) (γ : ℝ → T3Point) : Prop :=
  IsShortestGeodesic M p q γ ∧
    ∀ η : ℝ → T3Point, IsShortestGeodesic M p q η → Set.EqOn η γ (Set.Icc (0 : ℝ) 1)

/-- Riemannian distance `d_M(p, q)` on `(T³, M)` as the infimum of `C¹` curve lengths
over all deck-shifted lifts of `q`. -/
noncomputable def t3Dist (M : WarpedMetric) (p q : T3Point) : ℝ :=
  sInf {L : ℝ | ∃ (γ : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
    IsC1Curve γ ∧ γ 0 = p ∧ γ 1 = t3Shift q k ∧ L = curveLength M γ}

/-- Shortest-geodesic uniqueness radius `HasInjRadius M r`: `0 < r` and every
pair of points `p, q` on `(T³, M)` with `t3Dist M p q < r` has a unique shortest
constant-speed geodesic segment. The step to `r ≤ inj(T³, M)` uses Bishop's cut-locus
density theorem (R. L. Bishop, Proc. Amer. Math. Soc. 65 (1977), 133-136) and is not
proved in Lean. -/
def HasInjRadius (M : WarpedMetric) (r : ℝ) : Prop :=
  0 < r ∧ ∀ p q : T3Point, t3Dist M p q < r →
    ∃ γ : ℝ → T3Point, IsUniqueShortestGeodesic M p q γ

/-- A closed geodesic `α : ℝ → T3Point` on `(T³, M)` of period `1` modulo a nonzero
deck shift `k ∈ ℤ³`, satisfying the exact Euler–Lagrange geodesic equations of
`g = dx² + dy² + a(x, y)² dz²`. -/
def IsClosedGeodesic (M : WarpedMetric) (α : ℝ → T3Point) : Prop :=
  ContDiff ℝ 2 α ∧
  (∃ k : ℤ × ℤ × ℤ, k ≠ (0, 0, 0) ∧ ∀ s : ℝ, α (s + 1) = t3Shift (α s) k) ∧
  (∀ s : ℝ, deriv (fun t => (deriv α t).1) s =
    M.warp ((α s).1, (α s).2.1) * (deriv (fun x => M.warp (x, (α s).2.1)) (α s).1) *
      ((deriv α s).2.2) ^ 2) ∧
  (∀ s : ℝ, deriv (fun t => (deriv α t).2.1) s =
    M.warp ((α s).1, (α s).2.1) * (deriv (fun y => M.warp ((α s).1, y)) (α s).2.1) *
      ((deriv α s).2.2) ^ 2) ∧
  (∀ s : ℝ, deriv (fun t => (M.warp ((α t).1, (α t).2.1)) ^ 2 * (deriv α t).2.2) s = 0)

/-- Global cyclic geodesic pursuit solution where consecutive agents never collide
(Gekhtman §4, eq. (2)): for some shortest-geodesic uniqueness radius `r`
(`HasInjRadius M r`; see the docstring of `HasInjRadius`), every consecutive agent distance
satisfies `t3Dist M (agent i t) (agent (i+1) t) < r` for all `t ≥ 0` (in particular at
`t = 0`), each agent `i` has a unique shortest geodesic segment `seg i t` of strictly
positive length to its cyclic successor `i + 1 (mod N)`, and moves at unit speed along its
initial tangent direction `(1 / L) • (seg i t)'(0)`. -/
def IsCyclicPursuit (M : WarpedMetric) (N : ℕ) (hN : 0 < N)
    (agent : Fin N → ℝ → T3Point) (seg : Fin N → ℝ → ℝ → T3Point) : Prop :=
  (∃ r : ℝ, HasInjRadius M r ∧
    ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
      t3Dist M (agent i t) (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ t) < r) ∧
  (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
    IsUniqueShortestGeodesic M (agent i t) (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hN⟩ t) (seg i t)) ∧
  (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t → 0 < curveLength M (seg i t)) ∧
  (∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (agent i)
      ((1 / curveLength M (seg i t)) • deriv (seg i t) 0) (Set.Ici (0 : ℝ)) t) ∧
  (∀ i : Fin N, ∀ t : ℝ, 0 < t →
    HasDerivAt (agent i) ((1 / curveLength M (seg i t)) • deriv (seg i t) 0) t)

/-- Concatenated pursuit loop `β^t(s)` on `ℝ / ℤ` joining `N` segments `seg i t`
(`i : Fin N`) on equal parameter slots `[i/N, (i+1)/N)`. -/
noncomputable def pursuitLoop (N : ℕ) (hN : 0 < N)
    (seg : Fin N → ℝ → ℝ → T3Point) (t s : ℝ) : T3Point :=
  let u : ℝ := s - (Int.floor s : ℝ)
  let jNat : ℕ := min (N - 1) (Nat.floor ((N : ℝ) * u))
  seg ⟨jNat, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩ t
    ((N : ℝ) * u - (jNat : ℝ))

/-- A loop `α : ℝ → T3Point` on `T³` parametrized by the unit circle `ℝ / ℤ`, i.e.,
`1`-periodic modulo a deck translation `k ∈ ℤ³`. -/
def IsT3Loop (α : ℝ → T3Point) : Prop :=
  ∃ k : ℤ × ℤ × ℤ, ∀ s : ℝ, α (s + 1) = t3Shift (α s) k

/-- Uniform convergence of a loop family `β^t` to a loop `α` modulo rotations of the
parameter circle `ℝ / ℤ` (Gekhtman eq. (3)). -/
def ConvergesModRot (M : WarpedMetric) (β : ℝ → ℝ → T3Point) (α : ℝ → T3Point) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t : ℝ, T ≤ t →
    ∃ c : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, t3Dist M (β t s) (α (s + c)) < ε

/-- Smooth cutoff `χ(t) = smoothTransition (2 - 4 t²)`: identically `1` on `|t| ≤ 1/2`,
identically `0` on `|t| ≥ 1/√2`, and taking values in `[0, 1]`. -/
noncomputable def chiCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * t ^ 2)

/-- Principal representative of `x` modulo `2π` in `[-π, π]`. -/
noncomputable def wrapPi (x : ℝ) : ℝ :=
  x - 2 * Real.pi * (round (x / (2 * Real.pi)) : ℝ)

/-- Explicit smooth `2π`-periodic warping function on `T²`:
`a(x, y) = 1 + χ(x̃) exp(-1/x̃) [1 + (4/5) sin(y - 1/x̃)]` for `x̃ = wrapPi x > 0`,
and `a(x, y) = 1` for `x̃ ≤ 0`. -/
noncomputable def gekhtmanWarp (b : BasePoint) : ℝ :=
  1 + chiCutoff (wrapPi b.1) * expNegInvGlue (wrapPi b.1) *
    (1 + (4 / 5 : ℝ) * Real.sin (b.2 - (wrapPi b.1)⁻¹))

/-- Base-gradient vector `(∂_x a, ∂_y a)` of a warping function `a : BasePoint → ℝ`. -/
noncomputable def baseGrad (a : BasePoint → ℝ) (b : BasePoint) : BasePoint :=
  (deriv (fun x => a (x, b.2)) b.1, deriv (fun y => a (b.1, y)) b.2)

end GekhtmanPursuit
