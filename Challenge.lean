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
# Palomar Challenge: Smooth Three-Torus Counterexample to Gekhtman's Cyclic Pursuit Conjecture 4.1

Definitions verbatim as in `GekhtmanPursuit/Defs.lean`; five compared theorems
matched by `Solution.lean` via `comparator.json`:
1. `gekhtman_metric_smooth_and_ge_one`
2. `unique_shortest_fiber_geodesic`
3. `pursuit_velocity_asymptotic`
4. `cyclic_pursuit_infinite_winding`
5. `refutation_gekhtman_conjecture_4_1`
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

/-- `gekhtmanWarp` defines a smooth (`C^∞`) `2π`-periodic warped-product
Riemannian metric `M` on `T³` with `1 ≤ M.warp b ≤ 2` everywhere, matching
`1 + exp(-1/x) [1 + (4/5) sin(y - 1/x)]` on `0 < x < 1/2`, and admitting every fiber
`s ↦ (0, y₀, z₀ + 2π s)` as a closed geodesic. -/
theorem gekhtman_metric_smooth_and_ge_one :
    ∃ M : WarpedMetric,
      M.warp = gekhtmanWarp ∧
      (∀ b : BasePoint, 1 ≤ M.warp b ∧ M.warp b ≤ 2) ∧
      (∀ x y : ℝ, 0 < x → x < 1 / 2 →
        M.warp (x, y) = 1 + Real.exp (-1 / x) * (1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x))) ∧
      (∀ y₀ z₀ : ℝ, IsClosedGeodesic M (fun s => (0, y₀, z₀ + 2 * Real.pi * s))) := by
  sorry

/-- Existence and uniqueness of the minimizing fiber-shifted geodesic segment
on `(T³, M)` for all sufficiently large `N ≥ 3` (`h = 2π / N`), every base point `b`,
and every fiber shift `z`, with length bounded in `[h, h * M.warp b]`. -/
theorem unique_shortest_fiber_geodesic (M : WarpedMetric) (hM : M.warp = gekhtmanWarp) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let h : ℝ := 2 * Real.pi / (N : ℝ)
      ∀ (b : BasePoint) (z : ℝ),
        ∃ γ : ℝ → T3Point,
          IsUniqueShortestGeodesic M (b.1, b.2, z) (b.1, b.2, z + h) γ ∧
          h ≤ curveLength M γ ∧ curveLength M γ ≤ h * M.warp b := by
  sorry

/-- Assume `M.warp = gekhtmanWarp` and fix a sufficiently large `N ≥ 3` with `h = 2π / N`.
For any shortest constant-speed geodesic `γ` of length `L` from `(b, z)` to `(b, z + h)`,
where `b = (x, y)`, the base components `V(b)` of the initial unit tangent `γ'(0) / L`
satisfy `V(b) = -(h / 2) ∇a(b) + o(exp(-1/x))` as `x ↓ 0`, uniformly in `y` and `z`,
with `a = M.warp`. -/
theorem pursuit_velocity_asymptotic (M : WarpedMetric) (hM : M.warp = gekhtmanWarp) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let h : ℝ := 2 * Real.pi / (N : ℝ)
      ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
        ∀ (x y z : ℝ) (γ : ℝ → T3Point),
          0 < x → x < ε →
          IsShortestGeodesic M (x, y, z) (x, y, z + h) γ →
          let L := curveLength M γ
          let g := baseGrad M.warp (x, y)
          |(deriv γ 0).1 / L + (h / 2) * g.1| ≤ δ * Real.exp (-1 / x) ∧
          |(deriv γ 0).2.1 / L + (h / 2) * g.2| ≤ δ * Real.exp (-1 / x) := by
  sorry

/-- Existence of some `N ≥ 3` and a global symmetric `N`-agent cyclic geodesic pursuit
solution on `(T³, M)` in which consecutive agents never collide (admissible below a
shortest-geodesic uniqueness radius `HasInjRadius M r` for all `t ≥ 0`; see the docstring of
`HasInjRadius`), with segment lengths at least `2π / N`, positive base coordinate `x(t) > 0`,
`y(t) → +∞`, and `x(t) → 0⁺` as `t → +∞`. -/
theorem cyclic_pursuit_infinite_winding (M : WarpedMetric) (hM : M.warp = gekhtmanWarp) :
    ∃ (N : ℕ) (hN : 3 ≤ N)
      (x y z : ℝ → ℝ)
      (seg : Fin N → ℝ → ℝ → T3Point),
      let agent : Fin N → ℝ → T3Point :=
        fun i t => (x t, y t, z t + (i.1 : ℝ) * (2 * Real.pi / (N : ℝ)))
      IsCyclicPursuit M N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN) agent seg ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, 2 * Real.pi / (N : ℝ) ≤ curveLength M (seg i t)) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < x t) ∧
      Filter.Tendsto y Filter.atTop Filter.atTop ∧
      Filter.Tendsto x Filter.atTop (nhds 0) := by
  sorry

/-- Refutation of Gekhtman's Conjecture 4.1 on compact smooth Riemannian manifolds: there exist
a smooth warped-product 3-torus `(T³, M)`, `N ≥ 3`, and a global non-collapsing cyclic geodesic
pursuit solution `(agent, seg)` admissible below `HasInjRadius M r` with equal consecutive
segment lengths at every `t ≥ 0` and sum of the `N` segment lengths at least `2π` (by
`pursuitLoop_piecewise_constant_speed` in `GekhtmanPursuit/Dynamics.lean`, the pieces join at
the agents modulo the lattice and `pursuitLoop` runs on each of its `N` parameter pieces at
one and the same constant speed, the sum of the segment lengths), uniform subsequential
accumulation on the circle of fiber closed geodesics `s ↦ (0, y*, z* + 2π s)`, and failure to
converge modulo rotations of the parameter circle to any loop `α` (and in particular to any
closed geodesic). -/
theorem refutation_gekhtman_conjecture_4_1 :
    ∃ (M : WarpedMetric) (N : ℕ) (hN : 3 ≤ N)
      (agent : Fin N → ℝ → T3Point) (seg : Fin N → ℝ → ℝ → T3Point),
      IsCyclicPursuit M N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN) agent seg ∧
      (∀ t : ℝ, 0 ≤ t → ∀ i j : Fin N, curveLength M (seg i t) = curveLength M (seg j t)) ∧
      (∀ t : ℝ, 0 ≤ t → 2 * Real.pi ≤ ∑ i : Fin N, curveLength M (seg i t)) ∧
      (∀ yStar : ℝ, ∃ (seq : ℕ → ℝ) (zStar : ℝ),
        Filter.Tendsto seq Filter.atTop Filter.atTop ∧
        IsClosedGeodesic M (fun s => (0, yStar, zStar + 2 * Real.pi * s)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ s ∈ Set.Icc (0 : ℝ) 1,
          t3Dist M (pursuitLoop N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN) seg (seq k) s)
            (0, yStar, zStar + 2 * Real.pi * s) < ε) ∧
      (∀ α : ℝ → T3Point, IsT3Loop α → ¬ ConvergesModRot M (pursuitLoop N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN) seg) α) := by
  sorry

end GekhtmanPursuit
