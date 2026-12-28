/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit.Metric

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Short Fiber Geodesic BVP via Banach Contraction, Global Minimality, and Velocity Asymptotics

Constructs the unique shortest geodesic segment `geoCurve` on `(T³, M)` from `(b, z)`
to `(b, z + h)` for all sufficiently small `h = 2π / N` (`M.warp ≥ 1`):
- Explicit Dirichlet Green's operator `greenOp` on `[0, 1]` with `‖greenOp f‖_∞ ≤ (1/8) ‖f‖_∞`.
- Global `(1/2)`-contraction `bvpOp` on `C([0, 1], ℝ²)` yielding unique fixed point `u_b`,
  `C¹` constant-speed curve `geoCurve`, and globally Lipschitz unit pursuit velocity `pursuitVel`.
- Global length minimization across all `C¹` curves in all homotopy classes and strict uniqueness
  among constant-speed minimizers on `[0, 1]` via fiber Cauchy–Schwarz, pointwise Lipschitz Taylor
  expansion, integration by parts, Poincaré's inequality, and `ε`-arclength reparametrization
  (proving `unique_shortest_fiber_geodesic`).
- For `M.warp = gekhtmanWarp` and each fixed sufficiently large `N ≥ 3` (`h = 2π / N`),
  the base components `V(b)` of the initial unit tangent satisfy
  `V(b) = -(h/2) ∇a(b) + o(exp(-1/x))` as `x ↓ 0`, uniformly in `y` and `z`,
  where `a = M.warp` and `b = (x, y)` (`pursuit_velocity_asymptotic`).
  The proof uses the fixed-point estimate `‖u_b‖_∞ ≤ 2 ‖T_b 0‖_∞`.
-/

@[expose] public section

namespace GekhtmanPursuit

open scoped Topology NNReal
open MeasureTheory Filter Set

/-! ## Dirichlet Green's Operator on `[0, 1]` -/

/-- Banach space of continuous base displacements `u : [0, 1] → ℝ²`. -/
abbrev LoopSpace : Type := C(Set.Icc (0 : ℝ) 1, BasePoint)

/-- Continuous retraction `ℝ → [0, 1]`. -/
noncomputable def clamp01 (s : ℝ) : Set.Icc (0 : ℝ) 1 :=
  Set.projIcc (0 : ℝ) 1 zero_le_one s

lemma clamp01_of_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : (clamp01 s : ℝ) = s := by
  simp [clamp01, Set.projIcc_of_mem zero_le_one hs]

lemma continuous_clamp01 : Continuous clamp01 := @continuous_projIcc ℝ _ 0 1 zero_le_one _ _

/-- Scalar Dirichlet Green's operator `(G f)(s) = (s - 1) ∫₀ˢ t f(t) dt - s ∫ₛ¹ (1 - t) f(t) dt`. -/
noncomputable def greenScalar (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (s - 1) * (∫ t in (0 : ℝ)..s, t * f t) - s * (∫ t in s..(1 : ℝ), (1 - t) * f t)

/-- First derivative of `greenScalar f` when `f` is continuous. -/
noncomputable def greenScalarDeriv (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..s, t * f t) - (∫ t in s..(1 : ℝ), (1 - t) * f t)

lemma greenScalar_zero (f : ℝ → ℝ) : greenScalar f 0 = 0 := by
  simp [greenScalar]

lemma greenScalar_one (f : ℝ → ℝ) : greenScalar f 1 = 0 := by
  simp [greenScalar]

lemma greenScalarDeriv_zero (f : ℝ → ℝ) :
    greenScalarDeriv f 0 = -(∫ t in (0 : ℝ)..1, (1 - t) * f t) := by
  simp [greenScalarDeriv]

lemma hasDerivAt_greenScalar {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (greenScalar f) (greenScalarDeriv f s) s := by
  have h1c : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hf
  have h2c : Continuous (fun t : ℝ => (1 - t) * f t) := (continuous_const.sub continuous_id).mul hf
  have hd1 : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, t * f t) (s * f s) s :=
    intervalIntegral.integral_hasDerivAt_right (h1c.intervalIntegrable 0 s)
      (h1c.stronglyMeasurableAtFilter _ _) h1c.continuousAt
  have hd2 : HasDerivAt (fun x : ℝ => ∫ t in x..(1 : ℝ), (1 - t) * f t) (-((1 - s) * f s)) s :=
    intervalIntegral.integral_hasDerivAt_left (h2c.intervalIntegrable s 1)
      (h2c.stronglyMeasurableAtFilter _ _) h2c.continuousAt
  have hm1 : HasDerivAt (fun x : ℝ => (x - 1) * ∫ t in (0 : ℝ)..x, t * f t)
      (1 * (∫ t in (0 : ℝ)..s, t * f t) + (s - 1) * (s * f s)) s :=
    ((hasDerivAt_id' s).sub_const 1).mul hd1
  have hm2 : HasDerivAt (fun x : ℝ => x * ∫ t in x..(1 : ℝ), (1 - t) * f t)
      (1 * (∫ t in s..(1 : ℝ), (1 - t) * f t) + s * -((1 - s) * f s)) s :=
    (hasDerivAt_id' s).mul hd2
  exact (hm1.sub hm2).congr_deriv (by unfold greenScalarDeriv; ring)

lemma hasDerivAt_greenScalarDeriv {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (greenScalarDeriv f) (f s) s := by
  have h1c : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hf
  have h2c : Continuous (fun t : ℝ => (1 - t) * f t) := (continuous_const.sub continuous_id).mul hf
  have hd1 : HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..x, t * f t) (s * f s) s :=
    intervalIntegral.integral_hasDerivAt_right (h1c.intervalIntegrable 0 s)
      (h1c.stronglyMeasurableAtFilter _ _) h1c.continuousAt
  have hd2 : HasDerivAt (fun x : ℝ => ∫ t in x..(1 : ℝ), (1 - t) * f t) (-((1 - s) * f s)) s :=
    intervalIntegral.integral_hasDerivAt_left (h2c.intervalIntegrable s 1)
      (h2c.stronglyMeasurableAtFilter _ _) h2c.continuousAt
  have hsub : HasDerivAt (greenScalarDeriv f) (s * f s - -((1 - s) * f s)) s := hd1.sub hd2
  exact hsub.congr_deriv (by ring)

lemma abs_greenScalar_le {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |greenScalar f s| ≤ (1 / 8 : ℝ) * M := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ 1 := hs.2
  have h1c : Continuous (fun t : ℝ => t * f t) := continuous_id.mul hf
  have h2c : Continuous (fun t : ℝ => (1 - t) * f t) := (continuous_const.sub continuous_id).mul hf
  have hI1 : |∫ t in (0 : ℝ)..s, t * f t| ≤ (s ^ 2 / 2) * M := by
    have hnorm : |∫ t in (0 : ℝ)..s, t * f t| ≤ ∫ t in (0 : ℝ)..s, t * M := by
      calc |∫ t in (0 : ℝ)..s, t * f t|
          = ‖∫ t in (0 : ℝ)..s, t * f t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in (0 : ℝ)..s, ‖t * f t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs0
        _ ≤ ∫ t in (0 : ℝ)..s, t * M := by
            refine intervalIntegral.integral_mono_on hs0
              (h1c.norm.intervalIntegrable 0 s) ((continuous_id.mul continuous_const).intervalIntegrable 0 s)
              fun t ht => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left (hbound t ⟨ht.1, le_trans ht.2 hs1⟩) ht.1
    have heval : ∫ t in (0 : ℝ)..s, t * M = (s ^ 2 / 2) * M := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) s, HasDerivAt (fun x : ℝ => (x ^ 2 / 2) * M) (t * M) t := by
        intro t _
        convert (((hasDerivAt_pow 2 t).div_const 2).mul_const M) using 1 <;> ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.mul continuous_const).intervalIntegrable 0 s)]
      ring
    linarith
  have hI2 : |∫ t in s..(1 : ℝ), (1 - t) * f t| ≤ ((1 - s) ^ 2 / 2) * M := by
    have hnorm : |∫ t in s..(1 : ℝ), (1 - t) * f t| ≤ ∫ t in s..(1 : ℝ), (1 - t) * M := by
      calc |∫ t in s..(1 : ℝ), (1 - t) * f t|
          = ‖∫ t in s..(1 : ℝ), (1 - t) * f t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ t in s..(1 : ℝ), ‖(1 - t) * f t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hs1
        _ ≤ ∫ t in s..(1 : ℝ), (1 - t) * M := by
            refine intervalIntegral.integral_mono_on hs1
              (h2c.norm.intervalIntegrable s 1)
              (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable s 1)
              fun t ht => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
            exact mul_le_mul_of_nonneg_left (hbound t ⟨le_trans hs0 ht.1, ht.2⟩) (by linarith [ht.2])
    have heval : ∫ t in s..(1 : ℝ), (1 - t) * M = ((1 - s) ^ 2 / 2) * M := by
      have hd : ∀ t ∈ uIcc s (1 : ℝ),
          HasDerivAt (fun x : ℝ => -((1 - x) ^ 2 / 2) * M) ((1 - t) * M) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert ((((h1.pow 2).div_const 2).neg).mul_const M) using 1 <;> ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable s 1)]
      ring
    linarith
  unfold greenScalar
  have htri : |(s - 1) * (∫ t in (0 : ℝ)..s, t * f t) - s * (∫ t in s..(1 : ℝ), (1 - t) * f t)| ≤
      (1 - s) * |∫ t in (0 : ℝ)..s, t * f t| + s * |∫ t in s..(1 : ℝ), (1 - t) * f t| := by
    have h1 := abs_sub_le ((s - 1) * (∫ t in (0 : ℝ)..s, t * f t)) 0
      (s * (∫ t in s..(1 : ℝ), (1 - t) * f t))
    simp only [sub_zero, zero_sub, abs_neg, abs_mul] at h1
    rw [abs_of_nonpos (by linarith : s - 1 ≤ 0), neg_sub, abs_of_nonneg hs0] at h1
    exact h1
  have hcomb : (1 - s) * ((s ^ 2 / 2) * M) + s * (((1 - s) ^ 2 / 2) * M) =
      (s * (1 - s) / 2) * M := by ring
  have hquad : s * (1 - s) / 2 ≤ 1 / 8 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have hmul1 : (1 - s) * |∫ t in (0 : ℝ)..s, t * f t| ≤ (1 - s) * ((s ^ 2 / 2) * M) :=
    mul_le_mul_of_nonneg_left hI1 (by linarith)
  have hmul2 : s * |∫ t in s..(1 : ℝ), (1 - t) * f t| ≤ s * (((1 - s) ^ 2 / 2) * M) :=
    mul_le_mul_of_nonneg_left hI2 hs0
  have h3 : (s * (1 - s) / 2) * M ≤ (1 / 8 : ℝ) * M :=
    mul_le_mul_of_nonneg_right hquad hM
  linarith

/-- Vector Dirichlet Green's operator on `ℝ → BasePoint`. -/
noncomputable def greenOp (f : ℝ → BasePoint) (s : ℝ) : BasePoint :=
  (greenScalar (fun t => (f t).1) s, greenScalar (fun t => (f t).2) s)

noncomputable def greenOpDeriv (f : ℝ → BasePoint) (s : ℝ) : BasePoint :=
  (greenScalarDeriv (fun t => (f t).1) s, greenScalarDeriv (fun t => (f t).2) s)

lemma hasDerivAt_greenOp {f : ℝ → BasePoint} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (greenOp f) (greenOpDeriv f s) s :=
  (hasDerivAt_greenScalar (continuous_fst.comp hf) s).prodMk
    (hasDerivAt_greenScalar (continuous_snd.comp hf) s)

lemma hasDerivAt_greenOpDeriv {f : ℝ → BasePoint} (hf : Continuous f) (s : ℝ) :
    HasDerivAt (greenOpDeriv f) (f s) s :=
  (hasDerivAt_greenScalarDeriv (continuous_fst.comp hf) s).prodMk
    (hasDerivAt_greenScalarDeriv (continuous_snd.comp hf) s)

lemma greenOp_zero (f : ℝ → BasePoint) : greenOp f 0 = (0, 0) :=
  Prod.ext (greenScalar_zero _) (greenScalar_zero _)

lemma greenOp_one (f : ℝ → BasePoint) : greenOp f 1 = (0, 0) :=
  Prod.ext (greenScalar_one _) (greenScalar_one _)

/-! ## Geodesic BVP Contraction Operator `bvpOp` -/

/-- Base trajectory `t ↦ b + u(clamp01 t)` associated to `u : LoopSpace`. -/
noncomputable def evalPath (b : BasePoint) (u : LoopSpace) (t : ℝ) : BasePoint :=
  (b.1 + (u (clamp01 t)).1, b.2 + (u (clamp01 t)).2)

lemma continuous_evalPath (b : BasePoint) (u : LoopSpace) : Continuous (evalPath b u) :=
  (continuous_const.add (continuous_fst.comp (u.continuous.comp continuous_clamp01))).prodMk
    (continuous_const.add (continuous_snd.comp (u.continuous.comp continuous_clamp01)))

/-- Integrated inverse square warp `∫₀¹ 1 / a(b + u(t))² dt`. -/
noncomputable def invA2Int (M : WarpedMetric) (b : BasePoint) (u : LoopSpace) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / (M.warp (evalPath b u t)) ^ 2

/-- Constant fiber angular momentum `J(u) = h / ∫₀¹ a(b + u(t))⁻² dt`. -/
noncomputable def angMom (M : WarpedMetric) (h : ℝ) (b : BasePoint) (u : LoopSpace) : ℝ :=
  h / invA2Int M b u

/-- Geodesic base acceleration `F_b(u)(t) = (J(u)² / a(b + u(t))³) * ∇a(b + u(t))`. -/
noncomputable def bvpAccel (M : WarpedMetric) (h : ℝ) (b : BasePoint) (u : LoopSpace)
    (t : ℝ) : BasePoint :=
  let p := evalPath b u t
  let a := M.warp p
  let J := angMom M h b u
  let g := baseGrad M.warp p
  (J ^ 2 * g.1 / a ^ 3, J ^ 2 * g.2 / a ^ 3)

lemma continuous_baseGrad (M : WarpedMetric) : Continuous (baseGrad M.warp) := by
  have h1s := contDiff_infty_iff_fderiv.mp M.smooth
  have hdiff : Differentiable ℝ M.warp := h1s.1
  have hfd_cont : Continuous (fderiv ℝ M.warp) := h1s.2.continuous
  have hpx : (fun b : BasePoint => (baseGrad M.warp b).1) = fun b => fderiv ℝ M.warp b (1, 0) := by
    funext ⟨x, y⟩
    have hp : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hdiff (x, y)).hasFDerivAt.comp_hasDerivAt x hp).deriv
  have hpy : (fun b : BasePoint => (baseGrad M.warp b).2) = fun b => fderiv ℝ M.warp b (0, 1) := by
    funext ⟨x, y⟩
    have hp : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hdiff (x, y)).hasFDerivAt.comp_hasDerivAt y hp).deriv
  have h1 : Continuous (fun b : BasePoint => (baseGrad M.warp b).1) := by
    rw [hpx]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hfd_cont
  have h2 : Continuous (fun b : BasePoint => (baseGrad M.warp b).2) := by
    rw [hpy]
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hfd_cont
  exact h1.prodMk h2

private lemma hasDerivAt_warp_comp (M : WarpedMetric) {p : ℝ → BasePoint} {v : BasePoint} {t : ℝ}
    (hp : HasDerivAt p v t) :
    HasDerivAt (fun r => M.warp (p r))
      ((baseGrad M.warp (p t)).1 * v.1 + (baseGrad M.warp (p t)).2 * v.2) t := by
  have hdiffM : Differentiable ℝ M.warp := (contDiff_infty_iff_fderiv.mp M.smooth).1
  have hc := (hdiffM (p t)).hasFDerivAt.comp_hasDerivAt t hp
  have hvec : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hx0 : HasDerivAt (fun r : ℝ => (r, (p t).2)) ((1 : ℝ), (0 : ℝ)) (p t).1 :=
    (hasDerivAt_id (p t).1).prodMk (hasDerivAt_const (p t).1 (p t).2)
  have hy0 : HasDerivAt (fun r : ℝ => ((p t).1, r)) ((0 : ℝ), (1 : ℝ)) (p t).2 :=
    (hasDerivAt_const (p t).2 (p t).1).prodMk (hasDerivAt_id (p t).2)
  have hpx : (baseGrad M.warp (p t)).1 = fderiv ℝ M.warp (p t) (1, 0) :=
    ((hdiffM (p t)).hasFDerivAt.comp_hasDerivAt (p t).1 hx0).deriv
  have hpy : (baseGrad M.warp (p t)).2 = fderiv ℝ M.warp (p t) (0, 1) :=
    ((hdiffM (p t)).hasFDerivAt.comp_hasDerivAt (p t).2 hy0).deriv
  have hdecomp : fderiv ℝ M.warp (p t) v =
      (baseGrad M.warp (p t)).1 * v.1 + (baseGrad M.warp (p t)).2 * v.2 := by
    conv_lhs => rw [hvec]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← hpx, ← hpy]
    ring
  rwa [hdecomp] at hc

lemma continuous_bvpAccel (M : WarpedMetric) (h : ℝ) (b : BasePoint) (u : LoopSpace) :
    Continuous (bvpAccel M h b u) := by
  have hp : Continuous (evalPath b u) := continuous_evalPath b u
  have ha : Continuous (fun t => M.warp (evalPath b u t)) := M.smooth.continuous.comp hp
  have hg : Continuous (fun t => baseGrad M.warp (evalPath b u t)) := (continuous_baseGrad M).comp hp
  have hane : ∀ t, (M.warp (evalPath b u t)) ^ 3 ≠ 0 := fun t => pow_ne_zero 3 (M.pos _).ne'
  refine ((continuous_const.mul (continuous_fst.comp hg)).div (ha.pow 3) hane).prodMk ?_
  exact (continuous_const.mul (continuous_snd.comp hg)).div (ha.pow 3) hane

/-- Fixed-point operator for the geodesic BVP,
a contraction for `0 ≤ h` under the smallness condition of `bvpOp_contractingWith`. -/
noncomputable def bvpOp (M : WarpedMetric) (h : ℝ) (b : BasePoint) (u : LoopSpace) : LoopSpace where
  toFun s := greenOp (bvpAccel M h b u) s.1
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenOp (continuous_bvpAccel M h b u) s).continuousAt).comp
      continuous_subtype_val

/-- Global `C²` data package for a warped metric with `1 ≤ M.warp ≤ Amax`. -/
structure MetricBounds (M : WarpedMetric) where
  Amax : ℝ
  M1 : ℝ
  M2 : ℝ
  hA_ge : 1 ≤ Amax
  hM1_pos : 0 < M1
  hM2_pos : 0 < M2
  hwarp_ge : ∀ b, 1 ≤ M.warp b
  hwarp_le : ∀ b, M.warp b ≤ Amax
  hgrad_le : ∀ b, |(baseGrad M.warp b).1| ≤ M1 ∧ |(baseGrad M.warp b).2| ≤ M1
  hwarp_lip : ∀ b₁ b₂, |M.warp b₁ - M.warp b₂| ≤ M1 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|)
  hgrad_lip : ∀ b₁ b₂,
    |(baseGrad M.warp b₁).1 - (baseGrad M.warp b₂).1| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) ∧
    |(baseGrad M.warp b₁).2 - (baseGrad M.warp b₂).2| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|)

/-- Canonical Lipschitz constant `K_bvp` for `bvpOp` (scaled by `h²`). -/
def MetricBounds.Kbvp {M : WarpedMetric} (B : MetricBounds M) : ℝ :=
  2 * B.Amax ^ 7 * B.M1 ^ 2 + B.Amax ^ 4 * B.M2

lemma MetricBounds.Kbvp_pos {M : WarpedMetric} (B : MetricBounds M) : 0 < B.Kbvp := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have h1 := B.hM1_pos
  have h2 := B.hM2_pos
  unfold Kbvp
  positivity

lemma invA2Int_bounds {M : WarpedMetric} (B : MetricBounds M) (b : BasePoint) (u : LoopSpace) :
    1 / B.Amax ^ 2 ≤ invA2Int M b u ∧ invA2Int M b u ≤ 1 := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hc : Continuous (fun t => 1 / (M.warp (evalPath b u t)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  unfold invA2Int
  constructor
  · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      ((continuous_const (y := 1 / B.Amax ^ 2)).intervalIntegrable (μ := volume) 0 1)
      (hc.intervalIntegrable (μ := volume) 0 1) fun t _ => by
        refine one_div_le_one_div_of_le (pow_pos (M.pos _) 2) ?_
        exact pow_le_pow_left₀ (M.pos _).le (B.hwarp_le _) 2
    simpa using h
  · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      (hc.intervalIntegrable (μ := volume) 0 1)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1) fun t _ => by
        have h1 : (1 : ℝ) ≤ (M.warp (evalPath b u t)) ^ 2 := by
          have := B.hwarp_ge (evalPath b u t)
          nlinarith
        exact (div_le_one (pow_pos (M.pos _) 2)).mpr h1
    simpa using h

lemma angMom_bounds {M : WarpedMetric} (B : MetricBounds M) {h : ℝ} (hh : 0 ≤ h)
    (b : BasePoint) (u : LoopSpace) :
    h ≤ angMom M h b u ∧ angMom M h b u ≤ h * B.Amax ^ 2 := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  obtain ⟨hlo, hhi⟩ := invA2Int_bounds B b u
  have hIpos : 0 < invA2Int M b u := lt_of_lt_of_le (by positivity) hlo
  unfold angMom
  constructor
  · exact (le_div_iff₀ hIpos).mpr (by nlinarith)
  · calc h / invA2Int M b u
        ≤ h / (1 / B.Amax ^ 2) := div_le_div_of_nonneg_left hh (by positivity) hlo
      _ = h * B.Amax ^ 2 := by field_simp [hA.ne']

set_option maxHeartbeats 800000 in
/-- Joint Lipschitz bound on `bvpOp M h b₁ u₁` vs `bvpOp M h b₂ u₂` with respect to
`d = dist b₁ b₂ + dist u₁ u₂`. -/
lemma dist_bvpOp_le {M : WarpedMetric} (B : MetricBounds M) {h : ℝ} (hh : 0 ≤ h)
    (b₁ b₂ : BasePoint) (u₁ u₂ : LoopSpace) :
    dist (bvpOp M h b₁ u₁) (bvpOp M h b₂ u₂) ≤ h ^ 2 * B.Kbvp * (dist b₁ b₂ + dist u₁ u₂) := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hM1_nn : 0 ≤ B.M1 := B.hM1_pos.le
  have hM2_nn : 0 ≤ B.M2 := B.hM2_pos.le
  have hK_nn : 0 ≤ B.Kbvp := B.Kbvp_pos.le
  let d : ℝ := dist b₁ b₂ + dist u₁ u₂
  have hd_nn : 0 ≤ d := add_nonneg dist_nonneg dist_nonneg
  -- Step 1: Pointwise displacement `|p₁.1 - p₂.1| + |p₁.2 - p₂.2| ≤ 2 d`.
  have hpt_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(evalPath b₁ u₁ t).1 - (evalPath b₂ u₂ t).1| +
        |(evalPath b₁ u₁ t).2 - (evalPath b₂ u₂ t).2| ≤ 2 * d := by
    intro t ht
    have hb_dist : |b₁.1 - b₂.1| ≤ dist b₁ b₂ ∧ |b₁.2 - b₂.2| ≤ dist b₁ b₂ := by
      have h : dist b₁ b₂ = max (dist b₁.1 b₂.1) (dist b₁.2 b₂.2) := Prod.dist_eq
      rw [Real.dist_eq, Real.dist_eq] at h
      exact ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _⟩
    have hu_le : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) ≤ dist u₁ u₂ :=
      ContinuousMap.dist_apply_le_dist (clamp01 t)
    have hu_dist : |(u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1| ≤ dist u₁ u₂ ∧
        |(u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2| ≤ dist u₁ u₂ := by
      have h : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) =
          max (dist (u₁ (clamp01 t)).1 (u₂ (clamp01 t)).1) (dist (u₁ (clamp01 t)).2 (u₂ (clamp01 t)).2) :=
        Prod.dist_eq
      rw [Real.dist_eq, Real.dist_eq] at h
      exact ⟨le_trans (h ▸ le_max_left _ _) hu_le, le_trans (h ▸ le_max_right _ _) hu_le⟩
    have h1 : |(b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1)| ≤ d := by
      have hrew : (b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1) =
          (b₁.1 - b₂.1) + ((u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1) := by ring
      rw [hrew]
      linarith [abs_add_le (b₁.1 - b₂.1) ((u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1)]
    have h2 : |(b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2)| ≤ d := by
      have hrew : (b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2) =
          (b₁.2 - b₂.2) + ((u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2) := by ring
      rw [hrew]
      linarith [abs_add_le (b₁.2 - b₂.2) ((u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2)]
    change |(b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1)| +
      |(b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2)| ≤ 2 * d
    linarith
  -- Step 2: `|invA2Int b₁ u₁ - invA2Int b₂ u₂| ≤ 4 Amax M1 d`.
  have hI_diff : |invA2Int M b₁ u₁ - invA2Int M b₂ u₂| ≤ 4 * B.Amax * B.M1 * d := by
    have hc₁ : Continuous (fun t => 1 / (M.warp (evalPath b₁ u₁ t)) ^ 2) :=
      continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b₁ u₁)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')
    have hc₂ : Continuous (fun t => 1 / (M.warp (evalPath b₂ u₂ t)) ^ 2) :=
      continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b₂ u₂)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')
    unfold invA2Int
    rw [← intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => 1 / (M.warp (evalPath b₁ u₁ t)) ^ 2 - 1 / (M.warp (evalPath b₂ u₂ t)) ^ 2)
      (C := 4 * B.Amax * B.M1 * d) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        let a₁ := M.warp (evalPath b₁ u₁ t)
        let a₂ := M.warp (evalPath b₂ u₂ t)
        have ha₁ : 1 ≤ a₁ := B.hwarp_ge _
        have ha₂ : 1 ≤ a₂ := B.hwarp_ge _
        have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le _
        have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le _
        have hdiff_a : |a₁ - a₂| ≤ 2 * B.M1 * d := by
          have h1 := B.hwarp_lip (evalPath b₁ u₁ t) (evalPath b₂ u₂ t)
          have h2 := hpt_dist t htI
          nlinarith [B.hM1_pos]
        have hrew : 1 / a₁ ^ 2 - 1 / a₂ ^ 2 = (a₂ - a₁) * (a₁ + a₂) / (a₁ ^ 2 * a₂ ^ 2) := by
          field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
        rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_sub_comm,
          abs_of_pos (by linarith : 0 < a₁ + a₂),
          abs_of_pos (by positivity : 0 < a₁ ^ 2 * a₂ ^ 2)]
        have hden : (1 : ℝ) ≤ a₁ ^ 2 * a₂ ^ 2 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha₁) (one_le_pow₀ ha₂)
        have hnum : |a₁ - a₂| * (a₁ + a₂) ≤ (2 * B.M1 * d) * (2 * B.Amax) :=
          mul_le_mul hdiff_a (by linarith) (by linarith) (by positivity)
        have hdiv : |a₁ - a₂| * (a₁ + a₂) / (a₁ ^ 2 * a₂ ^ 2) ≤ |a₁ - a₂| * (a₁ + a₂) :=
          div_le_self (by positivity) hden
        linarith
    simpa [Real.norm_eq_abs] using hnorm
  -- Step 3: `|J₁² - J₂²| ≤ 8 h² Amax^7 M1 d`.
  have hJ_sq_diff : |(angMom M h b₁ u₁) ^ 2 - (angMom M h b₂ u₂) ^ 2| ≤
      8 * h ^ 2 * B.Amax ^ 7 * B.M1 * d := by
    obtain ⟨hI1_lo, _⟩ := invA2Int_bounds B b₁ u₁
    obtain ⟨hI2_lo, _⟩ := invA2Int_bounds B b₂ u₂
    have hI1_pos : 0 < invA2Int M b₁ u₁ := lt_of_lt_of_le (by positivity) hI1_lo
    have hI2_pos : 0 < invA2Int M b₂ u₂ := lt_of_lt_of_le (by positivity) hI2_lo
    obtain ⟨_, hJ1_hi⟩ := angMom_bounds B hh b₁ u₁
    obtain ⟨_, hJ2_hi⟩ := angMom_bounds B hh b₂ u₂
    have hJ1_nn : 0 ≤ angMom M h b₁ u₁ := le_trans hh (angMom_bounds B hh b₁ u₁).1
    have hJ2_nn : 0 ≤ angMom M h b₂ u₂ := le_trans hh (angMom_bounds B hh b₂ u₂).1
    have hJ_diff : |angMom M h b₁ u₁ - angMom M h b₂ u₂| ≤ 4 * h * B.Amax ^ 5 * B.M1 * d := by
      unfold angMom
      have hrew : h / invA2Int M b₁ u₁ - h / invA2Int M b₂ u₂ =
          h * (invA2Int M b₂ u₂ - invA2Int M b₁ u₁) / (invA2Int M b₁ u₁ * invA2Int M b₂ u₂) := by
        field_simp [hI1_pos.ne', hI2_pos.ne']
      rw [hrew, abs_div, abs_mul, abs_of_nonneg hh, abs_sub_comm,
        abs_of_pos (mul_pos hI1_pos hI2_pos)]
      have hden_ge : 1 / B.Amax ^ 4 ≤ invA2Int M b₁ u₁ * invA2Int M b₂ u₂ := by
        have hm := mul_le_mul hI1_lo hI2_lo (by positivity) hI1_pos.le
        have h4 : (1 / B.Amax ^ 2) * (1 / B.Amax ^ 2) = 1 / B.Amax ^ 4 := by
          field_simp [hA.ne'] <;> ring
        linarith
      calc h * |invA2Int M b₁ u₁ - invA2Int M b₂ u₂| / (invA2Int M b₁ u₁ * invA2Int M b₂ u₂)
          ≤ h * (4 * B.Amax * B.M1 * d) / (1 / B.Amax ^ 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hI_diff hh) (by positivity) hden_ge
        _ = 4 * h * B.Amax ^ 5 * B.M1 * d := by field_simp [hA.ne'] <;> ring
    have hfac : (angMom M h b₁ u₁) ^ 2 - (angMom M h b₂ u₂) ^ 2 =
        (angMom M h b₁ u₁ - angMom M h b₂ u₂) * (angMom M h b₁ u₁ + angMom M h b₂ u₂) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hJ1_nn hJ2_nn)]
    have hmul := mul_le_mul hJ_diff (by linarith : angMom M h b₁ u₁ + angMom M h b₂ u₂ ≤ 2 * h * B.Amax ^ 2)
      (add_nonneg hJ1_nn hJ2_nn) (by positivity)
    linarith
  -- Step 4: Pointwise bound on `bvpAccel M h b₁ u₁ t - bvpAccel M h b₂ u₂ t`.
  have haccel_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(bvpAccel M h b₁ u₁ t).1 - (bvpAccel M h b₂ u₂ t).1| ≤ 8 * h ^ 2 * B.Kbvp * d ∧
      |(bvpAccel M h b₁ u₁ t).2 - (bvpAccel M h b₂ u₂ t).2| ≤ 8 * h ^ 2 * B.Kbvp * d := by
    intro t ht
    let p₁ := evalPath b₁ u₁ t
    let p₂ := evalPath b₂ u₂ t
    let a₁ := M.warp p₁
    let a₂ := M.warp p₂
    let J₁ := angMom M h b₁ u₁
    let J₂ := angMom M h b₂ u₂
    have ha₁ : 1 ≤ a₁ := B.hwarp_ge p₁
    have ha₂ : 1 ≤ a₂ := B.hwarp_ge p₂
    have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le p₁
    have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le p₂
    have hJ₂_le : J₂ ^ 2 ≤ h ^ 2 * B.Amax ^ 4 := by
      have hJ2_nn : 0 ≤ J₂ := le_trans hh (angMom_bounds B hh b₂ u₂).1
      have hJ2_hi := (angMom_bounds B hh b₂ u₂).2
      have hsq := pow_le_pow_left₀ hJ2_nn hJ2_hi 2
      calc J₂ ^ 2 ≤ (h * B.Amax ^ 2) ^ 2 := hsq
        _ = h ^ 2 * B.Amax ^ 4 := by ring
    have hdiff_a : |a₁ - a₂| ≤ 2 * B.M1 * d := by
      have h1 := B.hwarp_lip p₁ p₂
      have h2 := hpt_dist t ht
      nlinarith [B.hM1_pos]
    have ha3_diff : |1 / a₁ ^ 3 - 1 / a₂ ^ 3| ≤ 6 * B.Amax ^ 2 * B.M1 * d := by
      have hrew : 1 / a₁ ^ 3 - 1 / a₂ ^ 3 =
          (a₂ - a₁) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2) / (a₁ ^ 3 * a₂ ^ 3) := by
        field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
      rw [hrew, abs_div, abs_mul, abs_sub_comm,
        abs_of_pos (by nlinarith : 0 < a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2),
        abs_of_pos (by positivity : 0 < a₁ ^ 3 * a₂ ^ 3)]
      have hden : (1 : ℝ) ≤ a₁ ^ 3 * a₂ ^ 3 := by
        have h1 : (1 : ℝ) ≤ a₁ ^ 3 := one_le_pow₀ ha₁
        have h2 : (1 : ℝ) ≤ a₂ ^ 3 := one_le_pow₀ ha₂
        nlinarith
      have hquad : a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 ≤ 3 * B.Amax ^ 2 := by nlinarith
      have hnum := mul_le_mul hdiff_a hquad (by nlinarith) (by positivity)
      have hdiv := div_le_self (by positivity : 0 ≤ |a₁ - a₂| * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2)) hden
      linarith
    -- Helper for either coordinate `g₁, g₂` with `|g₁|, |g₂| ≤ M1` and `|g₁ - g₂| ≤ 2 M2 d`.
    have hcoord : ∀ (g₁ g₂ : ℝ), |g₁| ≤ B.M1 → |g₂| ≤ B.M1 → |g₁ - g₂| ≤ 2 * B.M2 * d →
        |J₁ ^ 2 * g₁ / a₁ ^ 3 - J₂ ^ 2 * g₂ / a₂ ^ 3| ≤ 8 * h ^ 2 * B.Kbvp * d := by
      intro g₁ g₂ hg₁ hg₂ hgdiff
      have hsplit : J₁ ^ 2 * g₁ / a₁ ^ 3 - J₂ ^ 2 * g₂ / a₂ ^ 3 =
          ((J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3)) +
          (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3) + J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3)) := by
        field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
      rw [hsplit]
      have htri1 := abs_add_le ((J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3))
        (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3) + J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3))
      have htri2 := abs_add_le (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3))
        (J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3))
      have ha1_3 : (1 : ℝ) ≤ a₁ ^ 3 := one_le_pow₀ ha₁
      have hT1 : |(J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3)| ≤ 8 * h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
        rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
        have hga : |g₁| / a₁ ^ 3 ≤ B.M1 := le_trans (div_le_self (abs_nonneg _) ha1_3) hg₁
        have hm := mul_le_mul hJ_sq_diff hga (by positivity) (by positivity)
        linarith
      have hT2 : |J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3)| ≤ 2 * h ^ 2 * B.Amax ^ 4 * B.M2 * d := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
        have hga : |g₁ - g₂| / a₁ ^ 3 ≤ 2 * B.M2 * d :=
          le_trans (div_le_self (abs_nonneg _) ha1_3) hgdiff
        have hm := mul_le_mul hJ₂_le hga (by positivity) (by positivity)
        linarith
      have hT3 : |J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3)| ≤ 6 * h ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 : J₂ ^ 2 * |g₂| ≤ h ^ 2 * B.Amax ^ 4 * B.M1 :=
          mul_le_mul hJ₂_le hg₂ (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 ha3_diff (abs_nonneg _) (by positivity)
        linarith
      have hA6_le : B.Amax ^ 6 ≤ B.Amax ^ 7 := by
        have h1 : (1 : ℝ) ≤ B.Amax := B.hA_ge
        have h6 : 0 ≤ B.Amax ^ 6 := by positivity
        nlinarith [pow_succ B.Amax 6]
      have hsum_le : 8 * h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d +
          2 * h ^ 2 * B.Amax ^ 4 * B.M2 * d +
          6 * h ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d ≤ 8 * h ^ 2 * B.Kbvp * d := by
        unfold MetricBounds.Kbvp
        have h1 : 6 * h ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d ≤ 6 * h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
          have : 0 ≤ 6 * h ^ 2 * B.M1 ^ 2 * d := by positivity
          nlinarith
        have h2 : 0 ≤ h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by positivity
        have h3 : 0 ≤ h ^ 2 * B.Amax ^ 4 * B.M2 * d := by positivity
        linarith
      linarith
    have hg_lip := B.hgrad_lip p₁ p₂
    have hpt := hpt_dist t ht
    exact ⟨hcoord _ _ (B.hgrad_le p₁).1 (B.hgrad_le p₂).1 (by nlinarith [B.hM2_pos]),
           hcoord _ _ (B.hgrad_le p₁).2 (B.hgrad_le p₂).2 (by nlinarith [B.hM2_pos])⟩
  -- Step 5: Apply `abs_greenScalar_le` to the difference `bvpAccel M h b₁ u₁ - bvpAccel M h b₂ u₂`.
  rw [ContinuousMap.dist_le (by positivity)]
  intro ⟨s, hs⟩
  change dist (greenOp (bvpAccel M h b₁ u₁) s) (greenOp (bvpAccel M h b₂ u₂) s) ≤ _
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hsub_green : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
      greenScalar f₁ s - greenScalar f₂ s = greenScalar (fun t => f₁ t - f₂ t) s := by
    intro f₁ f₂ hf₁ hf₂
    unfold greenScalar
    have h1a : IntervalIntegrable (fun t => t * f₁ t) volume 0 s :=
      (continuous_id.mul hf₁).intervalIntegrable (μ := volume) 0 s
    have h1b : IntervalIntegrable (fun t => t * f₂ t) volume 0 s :=
      (continuous_id.mul hf₂).intervalIntegrable (μ := volume) 0 s
    have h2a : IntervalIntegrable (fun t => (1 - t) * f₁ t) volume s 1 :=
      (((continuous_const (y := (1 : ℝ))).sub continuous_id).mul hf₁).intervalIntegrable (μ := volume) s 1
    have h2b : IntervalIntegrable (fun t => (1 - t) * f₂ t) volume s 1 :=
      (((continuous_const (y := (1 : ℝ))).sub continuous_id).mul hf₂).intervalIntegrable (μ := volume) s 1
    have hi1 : (∫ t in (0 : ℝ)..s, t * f₁ t) - (∫ t in (0 : ℝ)..s, t * f₂ t) =
        ∫ t in (0 : ℝ)..s, t * (f₁ t - f₂ t) := by
      rw [← intervalIntegral.integral_sub h1a h1b]
      exact intervalIntegral.integral_congr fun t _ => by ring
    have hi2 : (∫ t in s..(1 : ℝ), (1 - t) * f₁ t) - (∫ t in s..(1 : ℝ), (1 - t) * f₂ t) =
        ∫ t in s..(1 : ℝ), (1 - t) * (f₁ t - f₂ t) := by
      rw [← intervalIntegral.integral_sub h2a h2b]
      exact intervalIntegral.integral_congr fun t _ => by ring
    dsimp only
    rw [← hi1, ← hi2]
    ring
  have hc1 := continuous_bvpAccel M h b₁ u₁
  have hc2 := continuous_bvpAccel M h b₂ u₂
  have hbound1 : |greenScalar (fun t => (bvpAccel M h b₁ u₁ t).1) s -
      greenScalar (fun t => (bvpAccel M h b₂ u₂ t).1) s| ≤ h ^ 2 * B.Kbvp * d := by
    rw [hsub_green (fun t => (bvpAccel M h b₁ u₁ t).1) (fun t => (bvpAccel M h b₂ u₂ t).1)
      (continuous_fst.comp hc1) (continuous_fst.comp hc2)]
    have hle : |greenScalar (fun t => (bvpAccel M h b₁ u₁ t).1 - (bvpAccel M h b₂ u₂ t).1) s| ≤
        (1 / 8 : ℝ) * (8 * h ^ 2 * B.Kbvp * d) :=
      abs_greenScalar_le ((continuous_fst.comp hc1).sub (continuous_fst.comp hc2))
        (by positivity : 0 ≤ 8 * h ^ 2 * B.Kbvp * d) (fun t ht => (haccel_diff t ht).1) hs
    linarith
  have hbound2 : |greenScalar (fun t => (bvpAccel M h b₁ u₁ t).2) s -
      greenScalar (fun t => (bvpAccel M h b₂ u₂ t).2) s| ≤ h ^ 2 * B.Kbvp * d := by
    rw [hsub_green (fun t => (bvpAccel M h b₁ u₁ t).2) (fun t => (bvpAccel M h b₂ u₂ t).2)
      (continuous_snd.comp hc1) (continuous_snd.comp hc2)]
    have hle : |greenScalar (fun t => (bvpAccel M h b₁ u₁ t).2 - (bvpAccel M h b₂ u₂ t).2) s| ≤
        (1 / 8 : ℝ) * (8 * h ^ 2 * B.Kbvp * d) :=
      abs_greenScalar_le ((continuous_snd.comp hc1).sub (continuous_snd.comp hc2))
        (by positivity : 0 ≤ 8 * h ^ 2 * B.Kbvp * d) (fun t ht => (haccel_diff t ht).2) hs
    linarith
  exact max_le hbound1 hbound2

/-- When `h² * B.Kbvp ≤ 1/2`, `bvpOp M h b` is a global `(1/2)`-contraction on `LoopSpace`. -/
lemma bvpOp_contractingWith {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) :
    ContractingWith (1 / 2 : ℝ≥0) (bvpOp M h b) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
  have h1 := dist_bvpOp_le B hh b b u₁ u₂
  rw [dist_self, zero_add] at h1
  calc dist (bvpOp M h b u₁) (bvpOp M h b u₂)
      ≤ h ^ 2 * B.Kbvp * dist u₁ u₂ := h1
    _ ≤ (1 / 2 : ℝ) * dist u₁ u₂ := mul_le_mul_of_nonneg_right hsmall dist_nonneg
    _ = ((1 / 2 : ℝ≥0) : ℝ) * dist u₁ u₂ := by norm_num

/-! ## Unique Fixed-Point Geodesic `geoCurve` and Energy / Length Minimality -/

/-- Unique fixed-point base displacement `u_b : LoopSpace` solving `u = bvpOp M h b u`. -/
noncomputable def bvpFixed {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) : LoopSpace :=
  (bvpOp_contractingWith B hh hsmall b).fixedPoint (bvpOp M h b)

lemma bvpFixed_eq {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) :
    bvpOp M h b (bvpFixed B hh hsmall b) = bvpFixed B hh hsmall b :=
  (bvpOp_contractingWith B hh hsmall b).fixedPoint_isFixedPt

/-- Instantaneous `O(h² ‖∇a(b)‖)` uniform displacement bound `‖u_b‖_∞ ≤ (1/4) h² Amax ‖∇a(b)‖`! -/
lemma norm_bvpFixed_le {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) :
    dist (0 : LoopSpace) (bvpFixed B hh hsmall b) ≤
      (1 / 4 : ℝ) * h ^ 2 * B.Amax * max |(baseGrad M.warp b).1| |(baseGrad M.warp b).2| := by
  let u := bvpFixed B hh hsmall b
  have h1 : dist (0 : LoopSpace) u ≤ 2 * dist (0 : LoopSpace) (bvpOp M h b 0) := by
    have htri : dist (0 : LoopSpace) u ≤
        dist (0 : LoopSpace) (bvpOp M h b 0) + dist (bvpOp M h b 0) (bvpOp M h b u) := by
      conv_lhs => rw [show u = bvpOp M h b u from (bvpFixed_eq B hh hsmall b).symm]
      exact dist_triangle _ _ _
    have hlip := dist_bvpOp_le B hh b b 0 u
    rw [dist_self, zero_add] at hlip
    have hhalf : h ^ 2 * B.Kbvp * dist (0 : LoopSpace) u ≤ (1 / 2 : ℝ) * dist (0 : LoopSpace) u :=
      mul_le_mul_of_nonneg_right hsmall dist_nonneg
    linarith
  -- Evaluate `bvpAccel M h b 0 t`: since `evalPath b 0 t = b` is constant, `J(0) = h * a(b)^2`!
  have hpath0 : ∀ t : ℝ, evalPath b (0 : LoopSpace) t = b := fun t => by
    ext <;> simp [evalPath]
  have hI0 : invA2Int M b (0 : LoopSpace) = 1 / (M.warp b) ^ 2 := by
    unfold invA2Int
    simp_rw [hpath0]
    simp
  have hJ0 : angMom M h b (0 : LoopSpace) = h * (M.warp b) ^ 2 := by
    unfold angMom
    rw [hI0]
    field_simp [(M.pos b).ne']
  have haccel0 : ∀ t : ℝ, bvpAccel M h b (0 : LoopSpace) t =
      (h ^ 2 * M.warp b * (baseGrad M.warp b).1, h ^ 2 * M.warp b * (baseGrad M.warp b).2) := by
    intro t
    unfold bvpAccel
    simp only [hpath0, hJ0]
    have hane : M.warp b ≠ 0 := (M.pos b).ne'
    ext <;> (field_simp [hane] <;> ring)
  let G : ℝ := max |(baseGrad M.warp b).1| |(baseGrad M.warp b).2|
  have hG_nn : 0 ≤ G := le_trans (abs_nonneg _) (le_max_left _ _)
  have h0_le : dist (0 : LoopSpace) (bvpOp M h b 0) ≤ (1 / 8 : ℝ) * h ^ 2 * B.Amax * G := by
    rw [ContinuousMap.dist_le (by
      have hA : 0 ≤ B.Amax := le_trans zero_le_one B.hA_ge
      positivity)]
    intro ⟨s, hs⟩
    change dist (0 : BasePoint) (greenOp (bvpAccel M h b 0) s) ≤ _
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
      zero_sub, zero_sub, abs_neg, abs_neg]
    have ha_le : M.warp b ≤ B.Amax := B.hwarp_le b
    have hbound1 : |greenScalar (fun t => (bvpAccel M h b 0 t).1) s| ≤ (1 / 8 : ℝ) * (h ^ 2 * B.Amax * G) := by
      refine abs_greenScalar_le (continuous_fst.comp (continuous_bvpAccel M h b 0)) (by
        have hA : 0 ≤ B.Amax := le_trans zero_le_one B.hA_ge
        positivity) (fun t _ => ?_) hs
      dsimp only [Function.comp_apply]
      rw [haccel0 t, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (M.pos b)]
      have h1' : M.warp b * |(baseGrad M.warp b).1| ≤ B.Amax * G :=
        mul_le_mul ha_le (le_max_left _ _) (abs_nonneg _) (le_trans zero_le_one B.hA_ge)
      have h2' := mul_le_mul_of_nonneg_left h1' (sq_nonneg h)
      linarith
    have hbound2 : |greenScalar (fun t => (bvpAccel M h b 0 t).2) s| ≤ (1 / 8 : ℝ) * (h ^ 2 * B.Amax * G) := by
      refine abs_greenScalar_le (continuous_snd.comp (continuous_bvpAccel M h b 0)) (by
        have hA : 0 ≤ B.Amax := le_trans zero_le_one B.hA_ge
        positivity) (fun t _ => ?_) hs
      dsimp only [Function.comp_apply]
      rw [haccel0 t, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_pos (M.pos b)]
      have h1' : M.warp b * |(baseGrad M.warp b).2| ≤ B.Amax * G :=
        mul_le_mul ha_le (le_max_right _ _) (abs_nonneg _) (le_trans zero_le_one B.hA_ge)
      have h2' := mul_le_mul_of_nonneg_left h1' (sq_nonneg h)
      linarith
    have hmax := max_le hbound1 hbound2
    dsimp only [greenOp]
    linarith
  change dist (0 : LoopSpace) u ≤ _
  linarith

/-- Global Lipschitz dependence of `b ↦ bvpFixed B hh hsmall b` in `b`. -/
lemma dist_bvpFixed_le {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b₁ b₂ : BasePoint) :
    dist (bvpFixed B hh hsmall b₁) (bvpFixed B hh hsmall b₂) ≤
      2 * h ^ 2 * B.Kbvp * dist b₁ b₂ := by
  let u₁ := bvpFixed B hh hsmall b₁
  let u₂ := bvpFixed B hh hsmall b₂
  have hlip : dist u₁ u₂ ≤ h ^ 2 * B.Kbvp * (dist b₁ b₂ + dist u₁ u₂) := by
    conv_lhs =>
      rw [show u₁ = bvpOp M h b₁ u₁ from (bvpFixed_eq B hh hsmall b₁).symm,
          show u₂ = bvpOp M h b₂ u₂ from (bvpFixed_eq B hh hsmall b₂).symm]
    exact dist_bvpOp_le B hh b₁ b₂ u₁ u₂
  have hhalf : h ^ 2 * B.Kbvp * dist u₁ u₂ ≤ (1 / 2 : ℝ) * dist u₁ u₂ :=
    mul_le_mul_of_nonneg_right hsmall dist_nonneg
  change dist u₁ u₂ ≤ _
  linarith

/-- The `C¹` fiber-shifted geodesic curve `geoCurve` from `(b, z)` to `(b, z + h)`. -/
noncomputable def geoCurve {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) (s : ℝ) : T3Point :=
  let u := bvpFixed B hh hsmall b
  let acc := bvpAccel M h b u
  let g := greenOp acc s
  let Z := z + ∫ t in (0 : ℝ)..s, angMom M h b u / (M.warp (evalPath b u t)) ^ 2
  (b.1 + g.1, b.2 + g.2, Z)

/-- Velocity vector of `geoCurve` at parameter `s`. -/
noncomputable def geoCurveDeriv {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (s : ℝ) : T3Point :=
  let u := bvpFixed B hh hsmall b
  let acc := bvpAccel M h b u
  let g' := greenOpDeriv acc s
  let Z' := angMom M h b u / (M.warp (evalPath b u s)) ^ 2
  (g'.1, g'.2, Z')

lemma geoCurve_base_eq_evalPath {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((geoCurve B hh hsmall b z s).1, (geoCurve B hh hsmall b z s).2.1) =
      evalPath b (bvpFixed B hh hsmall b) s := by
  let u := bvpFixed B hh hsmall b
  have hfix : greenOp (bvpAccel M h b u) s = u ⟨s, hs⟩ := by
    simpa [u, bvpOp] using congrArg (fun f : LoopSpace => f ⟨s, hs⟩) (bvpFixed_eq B hh hsmall b)
  have hcl : clamp01 s = ⟨s, hs⟩ := Subtype.ext (clamp01_of_mem hs)
  simp only [geoCurve, evalPath, hcl]
  ext
  · exact congrArg (b.1 + ·) (congrArg Prod.fst hfix)
  · exact congrArg (b.2 + ·) (congrArg Prod.snd hfix)

lemma hasDerivAt_geoCurve {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z s : ℝ) :
    HasDerivAt (geoCurve B hh hsmall b z) (geoCurveDeriv B hh hsmall b s) s := by
  let u := bvpFixed B hh hsmall b
  have hacc : Continuous (bvpAccel M h b u) := continuous_bvpAccel M h b u
  have hg1 := (hasDerivAt_greenScalar (continuous_fst.comp hacc) s).const_add b.1
  have hg2 := (hasDerivAt_greenScalar (continuous_snd.comp hacc) s).const_add b.2
  have hZc : Continuous (fun t => angMom M h b u / (M.warp (evalPath b u t)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  have hZd : HasDerivAt (fun x => z + ∫ t in (0 : ℝ)..x, angMom M h b u / (M.warp (evalPath b u t)) ^ 2)
      (angMom M h b u / (M.warp (evalPath b u s)) ^ 2) s :=
    (intervalIntegral.integral_hasDerivAt_right (hZc.intervalIntegrable 0 s)
      (hZc.stronglyMeasurableAtFilter _ _) hZc.continuousAt).const_add z
  exact hg1.prodMk (hg2.prodMk hZd)

lemma geoCurve_isC1 {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) :
    IsC1Curve (geoCurve B hh hsmall b z) := by
  have hd : deriv (geoCurve B hh hsmall b z) = geoCurveDeriv B hh hsmall b :=
    funext fun s => (hasDerivAt_geoCurve B hh hsmall b z s).deriv
  refine ⟨fun s _ => hd ▸ hasDerivAt_geoCurve B hh hsmall b z s, ?_⟩
  rw [hd]
  let u := bvpFixed B hh hsmall b
  have hacc : Continuous (bvpAccel M h b u) := continuous_bvpAccel M h b u
  have hc1 : Continuous (fun s => (greenOpDeriv (bvpAccel M h b u) s).1) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc) s).continuousAt
  have hc2 : Continuous (fun s => (greenOpDeriv (bvpAccel M h b u) s).2) :=
    continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc) s).continuousAt
  have hc3 : Continuous (fun s => angMom M h b u / (M.warp (evalPath b u s)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  exact (hc1.prodMk (hc2.prodMk hc3)).continuousOn

lemma geoCurve_endpoints {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) :
    geoCurve B hh hsmall b z 0 = (b.1, b.2, z) ∧
      geoCurve B hh hsmall b z 1 = (b.1, b.2, z + h) := by
  let u := bvpFixed B hh hsmall b
  constructor
  · simp [geoCurve, greenOp_zero]
  · have hZ1 : ∫ t in (0 : ℝ)..1, angMom M h b u / (M.warp (evalPath b u t)) ^ 2 = h := by
      have hfactor : (fun t : ℝ => angMom M h b u / (M.warp (evalPath b u t)) ^ 2) =
          fun t => angMom M h b u * (1 / (M.warp (evalPath b u t)) ^ 2) := by
        funext t; ring
      rw [hfactor, intervalIntegral.integral_const_mul]
      change angMom M h b u * invA2Int M b u = h
      have hIpos : 0 < invA2Int M b u :=
        lt_of_lt_of_le (by have := B.hA_ge; positivity) (invA2Int_bounds B b u).1
      exact div_mul_cancel₀ h hIpos.ne'
    simp only [geoCurve, greenOp_one, add_zero]
    congr 1
    congr 1
    exact congrArg (z + ·) hZ1

/-- Exact speed-constancy along `geoCurve` on `[0, 1]`. -/
lemma geoCurve_const_speed {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) :
    IsConstSpeed M (geoCurve B hh hsmall b z) (curveLength M (geoCurve B hh hsmall b z)) := by
  let γ := geoCurve B hh hsmall b z
  let u := bvpFixed B hh hsmall b
  let acc := bvpAccel M h b u
  let J := angMom M h b u
  have hacc : Continuous acc := continuous_bvpAccel M h b u
  -- Define `E(s) = (B' s).1² + (B' s).2² + J² / a(B s)²` on `[0, 1]` and show `E'(s) = 0`!
  let Bpath : ℝ → BasePoint := fun s => ((γ s).1, (γ s).2.1)
  let B' : ℝ → BasePoint := fun s => greenOpDeriv acc s
  let Efn : ℝ → ℝ := fun s => (B' s).1 ^ 2 + (B' s).2 ^ 2 + J ^ 2 / (M.warp (Bpath s)) ^ 2
  have hE_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, gNormSq M (γ s) (deriv γ s) = Efn s := by
    intro s hs
    have hd : deriv γ s = geoCurveDeriv B hh hsmall b s := (hasDerivAt_geoCurve B hh hsmall b z s).deriv
    have hbp : Bpath s = evalPath b u s := geoCurve_base_eq_evalPath B hh hsmall b z hs
    rw [hd, gNormSq]
    change (B' s).1 ^ 2 + (B' s).2 ^ 2 + (M.warp (Bpath s)) ^ 2 * (J / (M.warp (evalPath b u s)) ^ 2) ^ 2 =
      (B' s).1 ^ 2 + (B' s).2 ^ 2 + J ^ 2 / (M.warp (Bpath s)) ^ 2
    rw [hbp]
    have hane : M.warp (evalPath b u s) ≠ 0 := (M.pos _).ne'
    field_simp [hane]
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Efn 0 s := by
    intro s hs
    have hbp : Bpath s = evalPath b u s := geoCurve_base_eq_evalPath B hh hsmall b z hs
    have hd1 : HasDerivAt (fun t => (B' t).1) (acc s).1 s :=
      hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc) s
    have hd2 : HasDerivAt (fun t => (B' t).2) (acc s).2 s :=
      hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc) s
    have hdB : HasDerivAt Bpath (B' s) s :=
      ((hasDerivAt_greenScalar (continuous_fst.comp hacc) s).const_add b.1).prodMk
        ((hasDerivAt_greenScalar (continuous_snd.comp hacc) s).const_add b.2)
    have hchain : HasDerivAt (fun t => M.warp (Bpath t))
        ((baseGrad M.warp (Bpath s)).1 * (B' s).1 + (baseGrad M.warp (Bpath s)).2 * (B' s).2) s :=
      hasDerivAt_warp_comp M hdB
    have hinv2 : HasDerivAt (fun t => J ^ 2 / (M.warp (Bpath t)) ^ 2)
        (-(2 * J ^ 2 * ((baseGrad M.warp (Bpath s)).1 * (B' s).1 +
          (baseGrad M.warp (Bpath s)).2 * (B' s).2) / (M.warp (Bpath s)) ^ 3)) s := by
      have hsq : HasDerivAt (fun t => (M.warp (Bpath t)) ^ 2) _ s := hchain.pow 2
      have hdiv : HasDerivAt (fun t => J ^ 2 / (M.warp (Bpath t)) ^ 2) _ s :=
        (hasDerivAt_const s (J ^ 2)).div hsq (pow_ne_zero 2 (M.pos _).ne')
      exact hdiv.congr_deriv (by
        have hane : M.warp (Bpath s) ≠ 0 := (M.pos _).ne'
        field_simp [hane] <;> ring)
    have htot := ((hd1.pow 2).add (hd2.pow 2)).add hinv2
    exact htot.congr_deriv (by
      simp only [acc, bvpAccel, ← hbp, J]
      have hane : M.warp (Bpath s) ≠ 0 := (M.pos _).ne'
      field_simp [hane] <;> ring)
  have hE_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, Efn s = Efn 0 := by
    intro s hs
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (hE_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have h := (hE_deriv t ht).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
        rw [h.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp)
      hs ⟨le_rfl, zero_le_one⟩
  have hgn_const : ∀ s ∈ Set.Icc (0 : ℝ) 1, gNorm M (γ s) (deriv γ s) = Real.sqrt (Efn 0) := by
    intro s hs
    unfold gNorm
    rw [hE_eq s hs, hE_const s hs]
  have hlen : curveLength M γ = Real.sqrt (Efn 0) := by
    unfold curveLength
    rw [intervalIntegral.integral_congr (g := fun _ => Real.sqrt (Efn 0)) fun s hs => by
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact hgn_const s hs]
    simp
  intro s hs
  rw [hlen]
  exact hgn_const s hs

/-- Energy functional `∫₀¹ ‖η'(s)‖_g² ds`. -/
noncomputable def curveEnergy (M : WarpedMetric) (η : ℝ → T3Point) : ℝ :=
  ∫ s in (0 : ℝ)..1, gNormSq M (η s) (deriv η s)

lemma curveLength_geoCurve_sq {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) :
    (curveLength M (geoCurve B hh hsmall b z)) ^ 2 =
      curveEnergy M (geoCurve B hh hsmall b z) := by
  let γ := geoCurve B hh hsmall b z
  have hcs := geoCurve_const_speed B hh hsmall b z
  have hL_nn : 0 ≤ curveLength M γ := by
    rw [← hcs 0 ⟨le_rfl, zero_le_one⟩]
    exact Real.sqrt_nonneg _
  unfold curveEnergy
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1, gNormSq M (γ s) (deriv γ s) = (curveLength M γ) ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs' := hcs s hs
    unfold gNorm at hs'
    have hnn : 0 ≤ gNormSq M (γ s) (deriv γ s) := by
      unfold gNormSq; positivity
    rw [← hs', Real.sq_sqrt hnn]
  change (curveLength M γ) ^ 2 = ∫ s in (0 : ℝ)..1, gNormSq M (γ s) (deriv γ s)
  rw [intervalIntegral.integral_congr hcongr]
  simp

/-- 1D Poincaré inequality on `[0, 1]`: for `C¹` `f` with `f 0 = 0`,
`∫₀¹ f(s)² ds ≤ ∫₀¹ f'(s)² ds`. -/
lemma poincare_Icc_zero_one {f f' : ℝ → ℝ}
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hf'c : ContinuousOn f' (Set.Icc (0 : ℝ) 1)) (h0 : f 0 = 0) :
    ∫ s in (0 : ℝ)..1, (f s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (f' s) ^ 2 := by
  have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hf s hs).continuousAt.continuousWithinAt
  have hCS : (∫ r in (0 : ℝ)..1, |f' r|) ^ 2 ≤ ∫ r in (0 : ℝ)..1, (f' r) ^ 2 := by
    let c := ∫ r in (0 : ℝ)..1, |f' r|
    have hc1 : IntervalIntegrable (fun r => (|f' r| - c) ^ 2) volume 0 1 :=
      ((hf'c.abs.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hnonneg : 0 ≤ ∫ r in (0 : ℝ)..1, (|f' r| - c) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun r _ => sq_nonneg _
    have hexp : ∫ r in (0 : ℝ)..1, (|f' r| - c) ^ 2 =
        (∫ r in (0 : ℝ)..1, (f' r) ^ 2) - c ^ 2 := by
      have h1 : (fun r => (|f' r| - c) ^ 2) = fun r => (f' r) ^ 2 - (2 * c) * |f' r| + c ^ 2 := by
        funext r; rw [sub_sq, sq_abs]; ring
      have hi_sq : IntervalIntegrable (fun r => (f' r) ^ 2) volume 0 1 :=
        (hf'c.pow 2).intervalIntegrable_of_Icc zero_le_one
      have hi_abs : IntervalIntegrable (fun r => (2 * c) * |f' r|) volume 0 1 :=
        (continuousOn_const.mul hf'c.abs).intervalIntegrable_of_Icc zero_le_one
      have hi_c : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 1 :=
        continuousOn_const.intervalIntegrable_of_Icc zero_le_one
      rw [h1,
        intervalIntegral.integral_add (f := fun r => (f' r) ^ 2 - (2 * c) * |f' r|) (g := fun _ => c ^ 2)
          (hi_sq.sub hi_abs) hi_c,
        intervalIntegral.integral_sub (f := fun r => (f' r) ^ 2) (g := fun r => (2 * c) * |f' r|)
          hi_sq hi_abs,
        intervalIntegral.integral_const_mul]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      dsimp only [c]
      ring
    linarith
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, (f s) ^ 2 ≤ ∫ r in (0 : ℝ)..1, (f' r) ^ 2 := by
    intro s hs
    have hftc : f s = ∫ r in (0 : ℝ)..s, f' r := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hf r (by rw [Set.uIcc_of_le hs.1] at hr; exact ⟨hr.1, le_trans hr.2 hs.2⟩))
        ((hf'c.mono (fun r hr => ⟨hr.1, le_trans hr.2 hs.2⟩)).intervalIntegrable_of_Icc hs.1)
      linarith [h0]
    have hmono_int : ∫ r in (0 : ℝ)..s, |f' r| ≤ ∫ r in (0 : ℝ)..1, |f' r| := by
      have hi1 : IntervalIntegrable (fun r => |f' r|) volume 0 s :=
        (hf'c.abs.mono (fun r hr => ⟨hr.1, le_trans hr.2 hs.2⟩)).intervalIntegrable_of_Icc hs.1
      have hi2 : IntervalIntegrable (fun r => |f' r|) volume s 1 :=
        (hf'c.abs.mono (fun r hr => ⟨le_trans hs.1 hr.1, hr.2⟩)).intervalIntegrable_of_Icc hs.2
      have h1 := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have h2 : 0 ≤ ∫ r in s..(1 : ℝ), |f' r| :=
        intervalIntegral.integral_nonneg hs.2 fun _ _ => abs_nonneg _
      linarith
    have habs : |f s| ≤ ∫ r in (0 : ℝ)..1, |f' r| := by
      rw [hftc]
      calc |∫ r in (0 : ℝ)..s, f' r|
          = ‖∫ r in (0 : ℝ)..s, f' r‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ r in (0 : ℝ)..s, ‖f' r‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
        _ = ∫ r in (0 : ℝ)..s, |f' r| :=
            intervalIntegral.integral_congr fun _ _ => Real.norm_eq_abs _
        _ ≤ ∫ r in (0 : ℝ)..1, |f' r| := hmono_int
    have hsq : (f s) ^ 2 ≤ (∫ r in (0 : ℝ)..1, |f' r|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact le_trans hsq hCS
  calc ∫ s in (0 : ℝ)..1, (f s) ^ 2
      ≤ ∫ _s in (0 : ℝ)..1, (∫ r in (0 : ℝ)..1, (f' r) ^ 2) :=
        intervalIntegral.integral_mono_on zero_le_one
          ((hf_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
          (continuous_const.intervalIntegrable 0 1) hpt
    _ = ∫ r in (0 : ℝ)..1, (f' r) ^ 2 := by simp

set_option maxHeartbeats 800000 in
/-- Same-lift energy lower bound for `geoCurve` with a quadratic penalty
on the difference of the base velocities. -/
lemma curveEnergy_ge_geoCurve {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : h ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    (b : BasePoint) (z : ℝ) {η : ℝ → T3Point}
    (hη : IsC1Curve η) (hη0 : η 0 = (b.1, b.2, z)) (hη1 : η 1 = (b.1, b.2, z + h)) :
    let γ := geoCurve B hh hsmall b z
    curveEnergy M γ +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        (((deriv η s).1 - (deriv γ s).1) ^ 2 + ((deriv η s).2.1 - (deriv γ s).2.1) ^ 2) ≤
      curveEnergy M η := by
  intro γ
  let u := bvpFixed B hh hsmall b
  let acc := bvpAccel M h b u
  let J := angMom M h b u
  have hγ_C1 := geoCurve_isC1 B hh hsmall b z
  have hγ_end := geoCurve_endpoints B hh hsmall b z
  have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hη.1 s hs).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hγ_C1.1 s hs).continuousAt.continuousWithinAt
  -- Step 1: Fiber Cauchy–Schwarz for `η`: `∫ a(B_η)² (Z_η')² ≥ h² / g₁`.
  let Bη : ℝ → BasePoint := fun s => ((η s).1, (η s).2.1)
  let Bγ : ℝ → BasePoint := fun s => ((γ s).1, (γ s).2.1)
  let g₁ : ℝ := ∫ s in (0 : ℝ)..1, 1 / (M.warp (Bη s)) ^ 2
  let g₀ : ℝ := invA2Int M b u
  have hBη_cont : ContinuousOn Bη (Set.Icc (0 : ℝ) 1) :=
    (continuous_fst.continuousOn.comp hη_cont (fun _ hx => Set.mem_univ _)).prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.comp hη_cont (fun _ hx => Set.mem_univ _))
  have hinv_Bη_cont : ContinuousOn (fun s => 1 / (M.warp (Bη s)) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div ((M.smooth.continuous.continuousOn.comp hBη_cont (fun _ _ => Set.mem_univ _)).pow 2)
      (fun s _ => pow_ne_zero 2 (M.pos _).ne')
  have hg₁_lo : 1 / B.Amax ^ 2 ≤ g₁ := by
    have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      ((continuous_const (y := 1 / B.Amax ^ 2)).intervalIntegrable (μ := volume) 0 1)
      (hinv_Bη_cont.intervalIntegrable_of_Icc zero_le_one) fun s _ =>
        one_div_le_one_div_of_le (pow_pos (M.pos _) 2) (pow_le_pow_left₀ (M.pos _).le (B.hwarp_le _) 2)
    simpa [g₁] using h
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hg₁_pos : 0 < g₁ := lt_of_lt_of_le (by positivity) hg₁_lo
  have hg₀_lo := (invA2Int_bounds B b u).1
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le (by positivity) hg₀_lo
  have hZη_int : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = h := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact (hη.1 s hs).snd.snd
    have hc : ContinuousOn (fun s => (deriv η s).2.2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
    simp [hη0, hη1]
  have hfiber_CS : h ^ 2 / g₁ ≤ ∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 := by
    let c := h / g₁
    have ha_cont : ContinuousOn (fun s => M.warp (Bη s)) (Set.Icc (0 : ℝ) 1) :=
      M.smooth.continuous.continuousOn.comp hBη_cont (fun _ _ => Set.mem_univ _)
    have hdz_cont : ContinuousOn (fun s => (deriv η s).2.2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : ∫ s in (0 : ℝ)..1, (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 =
        (∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) - h ^ 2 / g₁ := by
      have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 =
          (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 - (2 * c) * (deriv η s).2.2 +
            c ^ 2 * (1 / (M.warp (Bη s)) ^ 2) := by
        intro s _
        have hane : M.warp (Bη s) ≠ 0 := (M.pos _).ne'
        field_simp [hane] <;> ring
      have hi1 : IntervalIntegrable (fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) volume 0 1 :=
        ((ha_cont.pow 2).mul (hdz_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun s => (2 * c) * (deriv η s).2.2) volume 0 1 :=
        (continuousOn_const.mul hdz_cont).intervalIntegrable_of_Icc zero_le_one
      have hi3 : IntervalIntegrable (fun s => c ^ 2 * (1 / (M.warp (Bη s)) ^ 2)) volume 0 1 :=
        (continuousOn_const.mul hinv_Bη_cont).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_congr h1,
        intervalIntegral.integral_add
          (f := fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 - (2 * c) * (deriv η s).2.2)
          (g := fun s => c ^ 2 * (1 / (M.warp (Bη s)) ^ 2)) (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub
          (f := fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2)
          (g := fun s => (2 * c) * (deriv η s).2.2) hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hZη_int]
      change (∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) - 2 * c * h + c ^ 2 * g₁ = _
      dsimp only [c]
      field_simp [hg₁_pos.ne'] <;> ring
    linarith
  -- Step 2: Exact fiber energy of `γ` equals `h² / g₀`.
  have hfiber_γ : ∫ s in (0 : ℝ)..1, (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2 = h ^ 2 / g₀ := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2 = J ^ 2 * (1 / (M.warp (evalPath b u s)) ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd : (deriv γ s).2.2 = J / (M.warp (evalPath b u s)) ^ 2 := by
        rw [(hasDerivAt_geoCurve B hh hsmall b z s).deriv]
        rfl
      have hbp : Bγ s = evalPath b u s := geoCurve_base_eq_evalPath B hh hsmall b z hs
      rw [hd, hbp]
      have hane : M.warp (evalPath b u s) ≠ 0 := (M.pos _).ne'
      field_simp [hane]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    change J ^ 2 * g₀ = h ^ 2 / g₀
    dsimp only [J, angMom, g₀]
    field_simp [hg₀_pos.ne']
  -- Step 3: Pointwise 1D Lipschitz Taylor inequality for `a(Bη s)⁻² - a(Bγ s)⁻²`.
  let v : ℝ → BasePoint := fun s => ((Bη s).1 - (Bγ s).1, (Bη s).2 - (Bγ s).2)
  let v' : ℝ → BasePoint := fun s => ((deriv η s).1 - (deriv γ s).1, (deriv η s).2.1 - (deriv γ s).2.1)
  have hpt_taylor : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      1 / (M.warp (Bη s)) ^ 2 - 1 / (M.warp (Bγ s)) ^ 2 ≤
        -(2 / (M.warp (Bγ s)) ^ 3) *
          ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) +
        (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2) := by
    intro s _
    let p : ℝ → BasePoint := fun t => ((Bγ s).1 + t * (v s).1, (Bγ s).2 + t * (v s).2)
    let q : ℝ → ℝ := fun t => 1 / (M.warp (p t)) ^ 2
    let q' : ℝ → ℝ := fun t =>
      -(2 / (M.warp (p t)) ^ 3) *
        ((baseGrad M.warp (p t)).1 * (v s).1 + (baseGrad M.warp (p t)).2 * (v s).2)
    have hdiffM : Differentiable ℝ M.warp := (contDiff_infty_iff_fderiv.mp M.smooth).1
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := by
      intro t
      have hp_d1 : HasDerivAt (fun r => (Bγ s).1 + r * (v s).1) (v s).1 t :=
        (((hasDerivAt_id' t).mul_const (v s).1).const_add (Bγ s).1).congr_deriv (by ring)
      have hp_d2 : HasDerivAt (fun r => (Bγ s).2 + r * (v s).2) (v s).2 t :=
        (((hasDerivAt_id' t).mul_const (v s).2).const_add (Bγ s).2).congr_deriv (by ring)
      have hp_d : HasDerivAt p (v s) t := hp_d1.prodMk hp_d2
      have hchain : HasDerivAt (fun r => M.warp (p r))
          ((baseGrad M.warp (p t)).1 * (v s).1 + (baseGrad M.warp (p t)).2 * (v s).2) t :=
        hasDerivAt_warp_comp M hp_d
      have hdiv : HasDerivAt (fun r => (1 : ℝ) / (M.warp (p r)) ^ 2) _ t :=
        (hasDerivAt_const t (1 : ℝ)).div (hchain.pow 2) (pow_ne_zero 2 (M.pos _).ne')
      exact hdiv.congr_deriv (by
        have hane : M.warp (p t) ≠ 0 := (M.pos _).ne'
        dsimp only [q']
        field_simp [hane] <;> ring)
    have hq'_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        q' t - q' 0 ≤ (12 * B.M1 ^ 2 + 4 * B.M2) * t * ((v s).1 ^ 2 + (v s).2 ^ 2) := by
      intro t ht
      let a₁ := M.warp (p t)
      let a₀ := M.warp (p 0)
      let D₁ := (baseGrad M.warp (p t)).1 * (v s).1 + (baseGrad M.warp (p t)).2 * (v s).2
      let D₀ := (baseGrad M.warp (p 0)).1 * (v s).1 + (baseGrad M.warp (p 0)).2 * (v s).2
      have ha₁ : 1 ≤ a₁ := B.hwarp_ge _
      have ha₀ : 1 ≤ a₀ := B.hwarp_ge _
      have hvl1 : |(p t).1 - (p 0).1| + |(p t).2 - (p 0).2| = t * (|(v s).1| + |(v s).2|) := by
        simp only [p, zero_mul, add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
        ring
      have hda : |a₁ - a₀| ≤ B.M1 * t * (|(v s).1| + |(v s).2|) := by
        have h1 := B.hwarp_lip (p t) (p 0)
        rw [hvl1] at h1
        linarith
      have hD₀ : |D₀| ≤ B.M1 * (|(v s).1| + |(v s).2|) := by
        have htri := abs_add_le ((baseGrad M.warp (p 0)).1 * (v s).1) ((baseGrad M.warp (p 0)).2 * (v s).2)
        rw [abs_mul, abs_mul] at htri
        have h1 := mul_le_mul_of_nonneg_right (B.hgrad_le (p 0)).1 (abs_nonneg (v s).1)
        have h2 := mul_le_mul_of_nonneg_right (B.hgrad_le (p 0)).2 (abs_nonneg (v s).2)
        linarith
      have hdD : |D₁ - D₀| ≤ B.M2 * t * (|(v s).1| + |(v s).2|) ^ 2 := by
        have hrew : D₁ - D₀ =
            ((baseGrad M.warp (p t)).1 - (baseGrad M.warp (p 0)).1) * (v s).1 +
            ((baseGrad M.warp (p t)).2 - (baseGrad M.warp (p 0)).2) * (v s).2 := by
          dsimp only [D₁, D₀]; ring
        rw [hrew]
        have htri := abs_add_le
          (((baseGrad M.warp (p t)).1 - (baseGrad M.warp (p 0)).1) * (v s).1)
          (((baseGrad M.warp (p t)).2 - (baseGrad M.warp (p 0)).2) * (v s).2)
        rw [abs_mul, abs_mul] at htri
        have hgl := B.hgrad_lip (p t) (p 0)
        rw [hvl1] at hgl
        have h1 := mul_le_mul_of_nonneg_right hgl.1 (abs_nonneg (v s).1)
        have h2 := mul_le_mul_of_nonneg_right hgl.2 (abs_nonneg (v s).2)
        nlinarith
      have hsplit : q' t - q' 0 =
          -(2 / a₁ ^ 3) * (D₁ - D₀) - 2 * D₀ * (1 / a₁ ^ 3 - 1 / a₀ ^ 3) := by
        dsimp only [q', a₁, a₀, D₁, D₀]
        ring
      have hinv3 : |1 / a₁ ^ 3 - 1 / a₀ ^ 3| ≤ 3 * |a₁ - a₀| := by
        have hrew : 1 / a₁ ^ 3 - 1 / a₀ ^ 3 =
            (a₀ - a₁) * (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2) / (a₁ ^ 3 * a₀ ^ 3) := by
          field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₀ ≠ 0)] <;> ring
        rw [hrew, abs_div, abs_mul, abs_sub_comm,
          abs_of_pos (by nlinarith : 0 < a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2),
          abs_of_pos (by positivity : 0 < a₁ ^ 3 * a₀ ^ 3)]
        have hfrac : (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2) / (a₁ ^ 3 * a₀ ^ 3) ≤ 3 := by
          rw [div_le_iff₀ (by positivity)]
          have ha0_3 : (1 : ℝ) ≤ a₀ ^ 3 := one_le_pow₀ ha₀
          have ha1_3 : (1 : ℝ) ≤ a₁ ^ 3 := one_le_pow₀ ha₁
          have ha0_nn : (0 : ℝ) ≤ a₀ := le_trans zero_le_one ha₀
          have ha1_nn : (0 : ℝ) ≤ a₁ := le_trans zero_le_one ha₁
          have h1 : a₁ ^ 2 ≤ a₁ ^ 3 * a₀ ^ 3 := by
            have hm := one_le_mul_of_one_le_of_one_le ha₁ ha0_3
            have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg a₁)
            linarith only [hmul, show a₁ ^ 2 * (a₁ * a₀ ^ 3) = a₁ ^ 3 * a₀ ^ 3 by ring,
              show a₁ ^ 2 * 1 = a₁ ^ 2 by ring]
          have h2 : a₁ * a₀ ≤ a₁ ^ 3 * a₀ ^ 3 := by
            have hm := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) ha₁) (one_le_pow₀ (n := 2) ha₀)
            have hmul := mul_le_mul_of_nonneg_left hm (mul_nonneg ha1_nn ha0_nn)
            linarith only [hmul, show a₁ * a₀ * (a₁ ^ 2 * a₀ ^ 2) = a₁ ^ 3 * a₀ ^ 3 by ring,
              show a₁ * a₀ * 1 = a₁ * a₀ by ring]
          have h3 : a₀ ^ 2 ≤ a₁ ^ 3 * a₀ ^ 3 := by
            have hm := one_le_mul_of_one_le_of_one_le ha1_3 ha₀
            have hmul := mul_le_mul_of_nonneg_left hm (sq_nonneg a₀)
            linarith only [hmul, show a₀ ^ 2 * (a₁ ^ 3 * a₀) = a₁ ^ 3 * a₀ ^ 3 by ring,
              show a₀ ^ 2 * 1 = a₀ ^ 2 by ring]
          linarith only [h1, h2, h3]
        have hmul := mul_le_mul_of_nonneg_left hfrac (abs_nonneg (a₁ - a₀))
        have heq : |a₁ - a₀| * ((a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2) / (a₁ ^ 3 * a₀ ^ 3)) =
            |a₁ - a₀| * (a₁ ^ 2 + a₁ * a₀ + a₀ ^ 2) / (a₁ ^ 3 * a₀ ^ 3) := by ring
        linarith
      have hq_abs : |q' t - q' 0| ≤ (6 * B.M1 ^ 2 + 2 * B.M2) * t * (|(v s).1| + |(v s).2|) ^ 2 := by
        have ha₁_pos : 0 < a₁ := lt_of_lt_of_le zero_lt_one ha₁
        have hM1_nn : 0 ≤ B.M1 := B.hM1_pos.le
        have hM2_nn : 0 ≤ B.M2 := B.hM2_pos.le
        rw [hsplit]
        have htri := abs_sub_le (-(2 / a₁ ^ 3) * (D₁ - D₀)) 0 (2 * D₀ * (1 / a₁ ^ 3 - 1 / a₀ ^ 3))
        simp only [sub_zero, zero_sub, abs_neg, abs_mul, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos ha₁_pos 3)] at htri
        have hA1 : 2 / a₁ ^ 3 * |D₁ - D₀| ≤ 2 * B.M2 * t * (|(v s).1| + |(v s).2|) ^ 2 := by
          have ha3 : 2 / a₁ ^ 3 ≤ 2 := div_le_self (by norm_num) (one_le_pow₀ ha₁)
          have hm := mul_le_mul ha3 hdD (abs_nonneg _) (by norm_num)
          linarith only [hm]
        have hA2 : 2 * |D₀| * |1 / a₁ ^ 3 - 1 / a₀ ^ 3| ≤ 6 * B.M1 ^ 2 * t * (|(v s).1| + |(v s).2|) ^ 2 := by
          have h1 : |1 / a₁ ^ 3 - 1 / a₀ ^ 3| ≤ 3 * B.M1 * t * (|(v s).1| + |(v s).2|) := by linarith only [hinv3, hda]
          have hm := mul_le_mul (mul_le_mul_of_nonneg_left hD₀ (by norm_num : (0 : ℝ) ≤ 2)) h1
            (abs_nonneg _) (by positivity)
          have hrew : 2 * (B.M1 * (|(v s).1| + |(v s).2|)) * (3 * B.M1 * t * (|(v s).1| + |(v s).2|)) =
              6 * B.M1 ^ 2 * t * (|(v s).1| + |(v s).2|) ^ 2 := by ring
          linarith only [hm, hrew]
        linarith only [htri, hA1, hA2]
      have hsq_l1 : (|(v s).1| + |(v s).2|) ^ 2 ≤ 2 * ((v s).1 ^ 2 + (v s).2 ^ 2) := by
        have hsqn : 0 ≤ (|(v s).1| - |(v s).2|) ^ 2 := sq_nonneg _
        nlinarith only [hsqn, sq_abs (v s).1, sq_abs (v s).2]
      have hle1 : q' t - q' 0 ≤ |q' t - q' 0| := le_abs_self _
      have hnn : 0 ≤ (6 * B.M1 ^ 2 + 2 * B.M2) * t := by
        have hM1_nn := B.hM1_pos.le; have hM2_nn := B.hM2_pos.le; have ht0 := ht.1; positivity
      have h2 := mul_le_mul_of_nonneg_left hsq_l1 hnn
      linarith only [hle1, hq_abs, h2]
    -- Integrate `q' t - q' 0 ≤ K_q * t * ‖v s‖²` over `[0, 1]` via `monotoneOn_of_deriv_nonneg`.
    let Kq : ℝ := 12 * B.M1 ^ 2 + 4 * B.M2
    let errFn : ℝ → ℝ := fun t => (Kq / 2) * ((v s).1 ^ 2 + (v s).2 ^ 2) * t ^ 2 - (q t - q 0 - t * q' 0)
    have herr_deriv : ∀ t : ℝ, HasDerivAt errFn
        (Kq * t * ((v s).1 ^ 2 + (v s).2 ^ 2) - (q' t - q' 0)) t := by
      intro t
      have h1 : HasDerivAt (fun r : ℝ => (Kq / 2) * ((v s).1 ^ 2 + (v s).2 ^ 2) * r ^ 2)
          (Kq * t * ((v s).1 ^ 2 + (v s).2 ^ 2)) t := by
        convert ((hasDerivAt_pow 2 t).const_mul ((Kq / 2) * ((v s).1 ^ 2 + (v s).2 ^ 2))) using 1 <;> ring
      have h2 : HasDerivAt (fun r : ℝ => q r - q 0 - r * q' 0) (q' t - q' 0) t := by
        convert ((hq_deriv t).sub_const (q 0)).sub ((hasDerivAt_id' t).mul_const (q' 0)) using 1 <;> ring
      exact h1.sub h2
    have herr_mono : MonotoneOn errFn (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ => (herr_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (herr_deriv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [(herr_deriv t).deriv]
      have h := hq'_lip t (interior_subset ht)
      linarith
    have h01 := herr_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hp1 : p 1 = Bη s := by ext <;> simp [p, v]
    have hp0 : p 0 = Bγ s := by ext <;> simp [p]
    have hq1 : q 1 = 1 / (M.warp (Bη s)) ^ 2 := by simp [q, hp1]
    have hq0 : q 0 = 1 / (M.warp (Bγ s)) ^ 2 := by simp [q, hp0]
    have hq'0 : q' 0 = -(2 / (M.warp (Bγ s)) ^ 3) *
        ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) := by
      simp [q', hp0]
    simp only [errFn, zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_self, zero_mul, sub_zero,
      one_pow, mul_one, one_mul, hq1, hq0, hq'0] at h01
    linarith
  -- Step 4: Convexity of `r ↦ 1/r` + integration of `hpt_taylor` + integration by parts + Poincaré!
  have hinv_conv : h ^ 2 / g₁ - h ^ 2 / g₀ ≥ -(J ^ 2) * (g₁ - g₀) := by
    have hrew : h ^ 2 / g₁ - h ^ 2 / g₀ - (-(J ^ 2) * (g₁ - g₀)) =
        h ^ 2 * (g₁ - g₀) ^ 2 / (g₀ ^ 2 * g₁) := by
      dsimp only [J, angMom, g₀]
      have hi_ne : invA2Int M b u ≠ 0 := hg₀_pos.ne'
      field_simp [hi_ne, hg₁_pos.ne'] <;> ring
    have hnn : 0 ≤ h ^ 2 * (g₁ - g₀) ^ 2 / (g₀ ^ 2 * g₁) := by positivity
    linarith
  have hv_cont : ContinuousOn v (Set.Icc (0 : ℝ) 1) :=
    ((continuous_fst.continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _)).sub
      (continuous_fst.continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _))).prodMk
    (((continuous_fst.comp continuous_snd).continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _)).sub
      ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)))
  have hv'_cont : ContinuousOn v' (Set.Icc (0 : ℝ) 1) :=
    ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).sub
      (continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _))).prodMk
    (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).sub
      ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)))
  have hv_deriv1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (v t).1) (v' s).1 s := fun s hs => by
    have h1 : HasDerivAt (fun t => (η t).1) (deriv η s).1 s := (hη.1 s hs).fst
    have h2 : HasDerivAt (fun t => (γ t).1) (deriv γ s).1 s := (hγ_C1.1 s hs).fst
    exact h1.sub h2
  have hv_deriv2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t => (v t).2) (v' s).2 s := fun s hs => by
    have h1 : HasDerivAt (fun t => (η t).2.1) (deriv η s).2.1 s := (hη.1 s hs).snd.fst
    have h2 : HasDerivAt (fun t => (γ t).2.1) (deriv γ s).2.1 s := (hγ_C1.1 s hs).snd.fst
    exact h1.sub h2
  have hv0 : v 0 = (0, 0) := by simp [v, Bη, Bγ, γ, hη0, hγ_end.1]
  have hv1 : v 1 = (0, 0) := by simp [v, Bη, Bγ, γ, hη1, hγ_end.2]
  -- Integration by parts: `∫₀¹ (Bγ' · v') = -∫₀¹ (Bγ'' · v)`.
  have hibp : ∫ s in (0 : ℝ)..1, ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) =
      -(∫ s in (0 : ℝ)..1, ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) := by
    have hacc_c : Continuous acc := continuous_bvpAccel M h b u
    let prodFn : ℝ → ℝ := fun s =>
      (greenOpDeriv acc s).1 * (v s).1 + (greenOpDeriv acc s).2 * (v s).2
    have hderiv_p : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt prodFn
          (((acc s).1 * (v s).1 + (acc s).2 * (v s).2) +
           ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2)) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd1 := (hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc_c) s).mul (hv_deriv1 s hs)
      have hd2 := (hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc_c) s).mul (hv_deriv2 s hs)
      have hdg := (hasDerivAt_geoCurve B hh hsmall b z s).deriv
      have hsum : HasDerivAt prodFn _ s := hd1.add hd2
      exact hsum.congr_deriv (by
        rw [hdg]
        dsimp only [geoCurveDeriv, greenOpDeriv, acc, u, Function.comp_apply]
        simp only [Function.comp_def]
        ring)
    have hint1 : IntervalIntegrable (fun s => (acc s).1 * (v s).1 + (acc s).2 * (v s).2) volume 0 1 :=
      (((continuous_fst.comp hacc_c).continuousOn.mul
          (continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))).add
        ((continuous_snd.comp hacc_c).continuousOn.mul
          (continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)))).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun s => (deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) volume 0 1 :=
      (((continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
          (continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _))).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
          (continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)))).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_p (hint1.add hint2)
    have hp0 : prodFn 0 = 0 := by simp [prodFn, hv0]
    have hp1 : prodFn 1 = 0 := by simp [prodFn, hv1]
    rw [hp0, hp1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
    linarith
  -- Integrate `hpt_taylor` over `[0, 1]` and multiply by `J²`.
  have hg_diff_bound : J ^ 2 * (g₁ - g₀) ≤
      -2 * (∫ s in (0 : ℝ)..1, ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) +
      J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) * ∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2) := by
    have hinv_Bγ_cont : ContinuousOn (fun s => 1 / (M.warp (evalPath b u s)) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b u)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')).continuousOn
    have hdiff_eq : g₁ - g₀ = ∫ s in (0 : ℝ)..1, (1 / (M.warp (Bη s)) ^ 2 - 1 / (M.warp (Bγ s)) ^ 2) := by
      have hg0_eq : g₀ = ∫ s in (0 : ℝ)..1, 1 / (M.warp (Bγ s)) ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only [Bγ, γ, u]
        rw [geoCurve_base_eq_evalPath B hh hsmall b z hs]
      rw [hg0_eq, ← intervalIntegral.integral_sub (hinv_Bη_cont.intervalIntegrable_of_Icc zero_le_one)
        ((hinv_Bγ_cont.congr fun s hs => by
          dsimp only [Bγ, γ, u]
          rw [geoCurve_base_eq_evalPath B hh hsmall b z hs]).intervalIntegrable_of_Icc zero_le_one)]
    have hBγ_cont : ContinuousOn Bγ (Set.Icc (0 : ℝ) 1) :=
      (continuous_fst.continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)).prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _))
    have hrhs_cont : ContinuousOn (fun s =>
        -(2 / (M.warp (Bγ s)) ^ 3) * ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) +
        (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2)) (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s => -(2 / (M.warp (Bγ s)) ^ 3)) (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const.div ((M.smooth.continuous.continuousOn.comp hBγ_cont (fun _ _ => Set.mem_univ _)).pow 3)
          (fun s _ => pow_ne_zero 3 (M.pos _).ne')).neg
      have h2 : ContinuousOn (fun s => (baseGrad M.warp (Bγ s)).1 * (v s).1 +
          (baseGrad M.warp (Bγ s)).2 * (v s).2) (Set.Icc (0 : ℝ) 1) :=
        (((continuous_fst.comp (continuous_baseGrad M)).continuousOn.comp hBγ_cont (fun _ _ => Set.mem_univ _)).mul
          (continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))).add
        (((continuous_snd.comp (continuous_baseGrad M)).continuousOn.comp hBγ_cont (fun _ _ => Set.mem_univ _)).mul
          (continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)))
      have h3 : ContinuousOn (fun s => (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2))
          (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.mul
          (((continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).add
           ((continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2))
      exact (h1.mul h2).add h3
    have hint_le := intervalIntegral.integral_mono_on zero_le_one
      ((hinv_Bη_cont.sub (hinv_Bγ_cont.congr fun s hs => by
        dsimp only [Bγ, γ, u]
        rw [geoCurve_base_eq_evalPath B hh hsmall b z hs])).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hrhs_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt_taylor
    change (∫ s in (0 : ℝ)..1, (1 / (M.warp (Bη s)) ^ 2 - 1 / (M.warp (Bγ s)) ^ 2)) ≤ _ at hint_le
    rw [← hdiff_eq] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (sq_nonneg J)
    rw [← intervalIntegral.integral_const_mul] at hmul
    have hsplit_rhs :
        ∫ s in (0 : ℝ)..1, J ^ 2 * (-(2 / (M.warp (Bγ s)) ^ 3) *
            ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) +
          (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2)) =
        -2 * (∫ s in (0 : ℝ)..1, ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) +
        J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) * ∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2) := by
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          J ^ 2 * (-(2 / (M.warp (Bγ s)) ^ 3) *
              ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) +
            (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2)) =
          (-2) * ((acc s).1 * (v s).1 + (acc s).2 * (v s).2) +
          (J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2)) * ((v s).1 ^ 2 + (v s).2 ^ 2) := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hbp := geoCurve_base_eq_evalPath B hh hsmall b z hs
        dsimp only [acc, bvpAccel, J]
        rw [← hbp]
        ring
      have hacc_c : Continuous acc := continuous_bvpAccel M h b u
      have hi1 : IntervalIntegrable (fun s => (-2) * ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) volume 0 1 :=
        (continuousOn_const.mul
          (((continuous_fst.comp hacc_c).continuousOn.mul
              (continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))).add
           ((continuous_snd.comp hacc_c).continuousOn.mul
              (continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))))).intervalIntegrable_of_Icc zero_le_one
      have hi2 : IntervalIntegrable (fun s => (J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2)) *
          ((v s).1 ^ 2 + (v s).2 ^ 2)) volume 0 1 :=
        (continuousOn_const.mul
          (((continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).add
           ((continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2))).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  -- Step 5: Poincaré inequality on `v` and combine base + fiber energy!
  have hpoinc : ∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2) ≤
      ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
    have hp1 := poincare_Icc_zero_one hv_deriv1
      (continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)) (congrArg Prod.fst hv0)
    have hp2 := poincare_Icc_zero_one hv_deriv2
      (continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)) (congrArg Prod.snd hv0)
    have hv1 : IntervalIntegrable (fun s => (v s).1 ^ 2) volume 0 1 :=
      ((continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hv2 : IntervalIntegrable (fun s => (v s).2 ^ 2) volume 0 1 :=
      ((continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hv1' : IntervalIntegrable (fun s => (v' s).1 ^ 2) volume 0 1 :=
      ((continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc zero_le_one
    have hv2' : IntervalIntegrable (fun s => (v' s).2 ^ 2) volume 0 1 :=
      ((continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc zero_le_one
    rw [intervalIntegral.integral_add (f := fun s => (v s).1 ^ 2) (g := fun s => (v s).2 ^ 2) hv1 hv2,
      intervalIntegral.integral_add (f := fun s => (v' s).1 ^ 2) (g := fun s => (v' s).2 ^ 2) hv1' hv2']
    linarith
  have hJ2_conv : J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) ≤ 1 / 2 := by
    have hJ_hi := (angMom_bounds B hh b u).2
    have hJ_nn : 0 ≤ J := le_trans hh (angMom_bounds B hh b u).1
    have hJ2 : J ^ 2 ≤ h ^ 2 * B.Amax ^ 4 := by
      have hsq := pow_le_pow_left₀ hJ_nn hJ_hi 2
      calc J ^ 2 ≤ (h * B.Amax ^ 2) ^ 2 := hsq
        _ = h ^ 2 * B.Amax ^ 4 := by ring
    have hK_nn : 0 ≤ (12 * B.M1 ^ 2 + 4 * B.M2) / 2 := by
      have := B.hM1_pos; have := B.hM2_pos; positivity
    have h1 := mul_le_mul_of_nonneg_right hJ2 hK_nn
    linarith
  -- Expand base energy difference `∫ ‖Bη'‖² - ∫ ‖Bγ'‖² = 2 ∫ (Bγ' · v') + ∫ ‖v'‖²`.
  have hbase_diff :
      (∫ s in (0 : ℝ)..1, ((deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2)) -
      (∫ s in (0 : ℝ)..1, ((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2)) =
      2 * (∫ s in (0 : ℝ)..1, ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2)) +
      ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
    have hc_η : ContinuousOn (fun s => (deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2)
    have hc_γ : ContinuousOn (fun s => (deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).pow 2)
    have hc_cross : ContinuousOn (fun s => 2 * ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_const.mul
        (((continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
            (continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _))).add
         (((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
            (continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _))))
    have hc_v' : ContinuousOn (fun s => (v' s).1 ^ 2 + (v' s).2 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2).add
        ((continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2)
    rw [← intervalIntegral.integral_sub (hc_η.intervalIntegrable_of_Icc zero_le_one)
        (hc_γ.intervalIntegrable_of_Icc zero_le_one)]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ((deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2) - ((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) =
        2 * ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) + ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
      intro s _
      dsimp only [v']
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hc_cross.intervalIntegrable_of_Icc zero_le_one)
        (hc_v'.intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_const_mul]
  -- Split `curveEnergy M η` and `curveEnergy M γ` into base + fiber!
  have hEη_split : curveEnergy M η =
      (∫ s in (0 : ℝ)..1, ((deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2)) +
      (∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) := by
    have hc1 : ContinuousOn (fun s => (deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2)
    have hc2 : ContinuousOn (fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((M.smooth.continuous.continuousOn.comp hBη_cont (fun _ _ => Set.mem_univ _)).pow 2).mul
        (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2)
    unfold curveEnergy gNormSq
    exact intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one)
  have hEγ_split : curveEnergy M γ =
      (∫ s in (0 : ℝ)..1, ((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2)) +
      (∫ s in (0 : ℝ)..1, (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2) := by
    have hBγ_cont : ContinuousOn Bγ (Set.Icc (0 : ℝ) 1) :=
      (continuous_fst.continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)).prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _))
    have hc1 : ContinuousOn (fun s => (deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).pow 2)
    have hc2 : ContinuousOn (fun s => (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      ((M.smooth.continuous.continuousOn.comp hBγ_cont (fun _ _ => Set.mem_univ _)).pow 2).mul
        (((continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).pow 2)
    unfold curveEnergy gNormSq
    exact intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc zero_le_one)
      (hc2.intervalIntegrable_of_Icc zero_le_one)
  have hEv_nn : 0 ≤ ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
  have hpoinc_mul : J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) *
      (∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2)) ≤
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
    calc J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) *
          (∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2))
        ≤ J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) *
            (∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2)) :=
          mul_le_mul_of_nonneg_left hpoinc (by have := B.hM1_pos; have := B.hM2_pos; positivity)
      _ ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) :=
          mul_le_mul_of_nonneg_right hJ2_conv hEv_nn
  linarith only [hfiber_CS, hfiber_γ, hinv_conv, hibp, hg_diff_bound, hpoinc_mul, hbase_diff, hEη_split, hEγ_split]

/-- Global length minimization of `geoCurve` among all `C¹` curves and strict uniqueness among
constant-speed minimizers on `[0, 1]` on `(T³, M)` from `(b, z)` to `(b, z + h)`. -/
lemma geoCurve_isUniqueShortestGeodesic {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh_pos : 0 < h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : h ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    (hshort : h * (B.Amax + 1) < 2 * Real.pi)
    (b : BasePoint) (z : ℝ) :
    let γ := geoCurve B hh_pos.le hsmall b z
    IsUniqueShortestGeodesic M (b.1, b.2, z) (b.1, b.2, z + h) γ ∧
      h ≤ curveLength M γ ∧ curveLength M γ ≤ h * M.warp b := by
  intro γ
  have hγ_C1 := geoCurve_isC1 B hh_pos.le hsmall b z
  have hγ_end := geoCurve_endpoints B hh_pos.le hsmall b z
  have hγ_cs := geoCurve_const_speed B hh_pos.le hsmall b z
  -- Step 1: Length comparison with any `C¹` curve `η` in homotopy class `k = (0, 0, 0)` via `ε`-arclength reparametrization.
  have hlen_zero_class : ∀ η : ℝ → T3Point,
      IsC1Curve η → η 0 = (b.1, b.2, z) → η 1 = (b.1, b.2, z + h) →
      curveLength M γ ≤ curveLength M η := by
    intro η hη hη0 hη1
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) := fun s hs =>
      (hη.1 s hs).continuousAt.continuousWithinAt
    have hLη_nn : 0 ≤ curveLength M η :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    have hLγ_nn : 0 ≤ curveLength M γ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    -- Show `curveLength M γ ≤ curveLength M η + ε` for every `ε > 0`.
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let L := curveLength M η
    let w : ℝ → ℝ := fun r => gNorm M (η (clamp01 r : ℝ)) (deriv η (clamp01 r : ℝ)) + ε
    have hw_cont : Continuous w := by
      have hcl : Continuous (fun r : ℝ => (clamp01 r : ℝ)) :=
        continuous_subtype_val.comp continuous_clamp01
      have h1 : Continuous (fun r => η (clamp01 r : ℝ)) :=
        hη_cont.comp_continuous hcl fun r => (clamp01 r).2
      have h2 : Continuous (fun r => deriv η (clamp01 r : ℝ)) :=
        hη.2.comp_continuous hcl fun r => (clamp01 r).2
      have ha : Continuous (fun r => M.warp ((η (clamp01 r : ℝ)).1, (η (clamp01 r : ℝ)).2.1)) :=
        M.smooth.continuous.comp ((continuous_fst.comp h1).prodMk (continuous_fst.comp (continuous_snd.comp h1)))
      have hsq : Continuous (fun r => gNormSq M (η (clamp01 r : ℝ)) (deriv η (clamp01 r : ℝ))) :=
        (((continuous_fst.comp h2).pow 2).add ((continuous_fst.comp (continuous_snd.comp h2)).pow 2)).add
          ((ha.pow 2).mul ((continuous_snd.comp (continuous_snd.comp h2)).pow 2))
      exact (Real.continuous_sqrt.comp hsq).add continuous_const
    have hw_ge : ∀ r : ℝ, ε ≤ w r := fun r => by
      dsimp only [w, gNorm]; linarith [Real.sqrt_nonneg (gNormSq M (η (clamp01 r : ℝ)) (deriv η (clamp01 r : ℝ)))]
    have hLε_pos : 0 < L + ε := by linarith
    let τ : ℝ → ℝ := fun s => (∫ r in (0 : ℝ)..s, w r) / (L + ε)
    have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (w s / (L + ε)) s := fun s =>
      (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 s)
        (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).div_const (L + ε)
    let c := ε / (L + ε)
    have hc_pos : 0 < c := div_pos hε hLε_pos
    have hmono : Monotone (fun s => τ s - c * s) :=
      monotone_of_deriv_nonneg
        (fun s => (HasDerivAt.sub (hτ_deriv s) ((hasDerivAt_id' s).const_mul c)).differentiableAt)
        fun s => by
          have hd : HasDerivAt (fun r => τ r - c * r) (w s / (L + ε) - c * 1) s :=
            HasDerivAt.sub (hτ_deriv s) ((hasDerivAt_id' s).const_mul c)
          rw [hd.deriv]
          have : c ≤ w s / (L + ε) := div_le_div_of_nonneg_right (hw_ge s) hLε_pos.le
          linarith
    have hτ_strict : StrictMono τ := fun a b hab => by
      have hm := hmono hab.le
      dsimp only at hm
      nlinarith
    have hτ_0 : τ 0 = 0 := by simp [τ]
    have hτ_1 : τ 1 = 1 := by
      unfold τ
      have hcongr : ∀ r ∈ Set.uIcc (0 : ℝ) 1, w r = gNorm M (η r) (deriv η r) + ε := by
        intro r hr
        rw [Set.uIcc_of_le zero_le_one] at hr
        simp [w, clamp01_of_mem hr]
      have hg_int : IntervalIntegrable (fun r => gNorm M (η r) (deriv η r)) volume 0 1 :=
        ((hw_cont.sub (continuous_const (y := ε))).continuousOn.congr fun r hr => by
          simp [w, clamp01_of_mem hr]).intervalIntegrable_of_Icc zero_le_one
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := fun r => gNorm M (η r) (deriv η r)) (g := fun _ => ε)
          hg_int (continuous_const.intervalIntegrable 0 1)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      exact div_self hLε_pos.ne'
    have hτ_surj : Function.Surjective τ := by
      intro y
      -- Since `τ'(s) ≥ ε / (L + ε) > 0`, `τ(s) ≥ c * s` for `s ≥ 0` and `τ(s) ≤ c * s` for `s ≤ 0`.
      let M := |y| / c + 1
      have hM_pos : 0 < M := by positivity
      have hhi : y ≤ τ M := by
        have h1 := hmono hM_pos.le
        simp only [hτ_0, mul_zero, sub_zero] at h1
        have h2 : |y| < c * M := by
          dsimp only [M]
          field_simp [hc_pos.ne']
          linarith
        linarith [le_abs_self y]
      have hlo : τ (-M) ≤ y := by
        have h1 := hmono (by linarith : -M ≤ 0)
        simp only [hτ_0, mul_zero, sub_zero] at h1
        have h2 : |y| < c * M := by
          dsimp only [M]
          field_simp [hc_pos.ne']
          linarith
        linarith [neg_abs_le y]
      have hcont : Continuous τ := (fun s => (hτ_deriv s).differentiableAt) |> Differentiable.continuous
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨s, hs⟩
    let iso : ℝ ≃o ℝ := hτ_strict.orderIsoOfSurjective τ hτ_surj
    let σ : ℝ → ℝ := iso.symm
    have hσ_cont : Continuous σ := iso.toHomeomorph.symm.continuous
    have hτσ : ∀ u : ℝ, τ (σ u) = u := iso.apply_symm_apply
    have hσ0 : σ 0 = 0 := by
      conv_lhs => rw [← hτ_0]
      exact iso.symm_apply_apply 0
    have hσ1 : σ 1 = 1 := by
      conv_lhs => rw [← hτ_1]
      exact iso.symm_apply_apply 1
    have hσ_mono : Monotone σ := iso.symm.monotone
    have hσ_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
      ⟨hσ0 ▸ hσ_mono hu.1, hσ1 ▸ hσ_mono hu.2⟩
    have hσ_deriv : ∀ u : ℝ, HasDerivAt σ ((L + ε) / w (σ u)) u := by
      intro u
      have hw_pos : 0 < w (σ u) / (L + ε) := div_pos (lt_of_lt_of_le hε (hw_ge (σ u))) hLε_pos
      have hinv := (hτ_deriv (σ u)).of_local_left_inverse hσ_cont.continuousAt hw_pos.ne'
        (Filter.Eventually.of_forall hτσ)
      convert hinv using 1
      rw [inv_div]
    -- Reparametrized curve `η_ε := η ∘ σ`.
    let ηε : ℝ → T3Point := η ∘ σ
    have hηε_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ηε (((L + ε) / w (σ u)) • deriv η (σ u)) u := by
      intro u hu
      have hd := (hη.1 (σ u) (hσ_Icc u hu)).scomp u (hσ_deriv u)
      simpa [ηε] using hd
    have hηε_C1 : IsC1Curve ηε := by
      refine ⟨fun u hu => (hηε_deriv u hu).deriv ▸ hηε_deriv u hu, ?_⟩
      have hcongr : Set.EqOn (deriv ηε) (fun u => ((L + ε) / w (σ u)) • deriv η (σ u)) (Set.Icc (0 : ℝ) 1) :=
        fun u hu => (hηε_deriv u hu).deriv
      have hc : ContinuousOn (fun u => ((L + ε) / w (σ u)) • deriv η (σ u)) (Set.Icc (0 : ℝ) 1) :=
        (continuous_const.div (hw_cont.comp hσ_cont)
          (fun u => (lt_of_lt_of_le hε (hw_ge (σ u))).ne')).continuousOn.smul
          (hη.2.comp hσ_cont.continuousOn hσ_Icc)
      exact hc.congr hcongr
    have hE_ηε_le : curveEnergy M ηε ≤ (L + ε) ^ 2 := by
      have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, gNormSq M (ηε u) (deriv ηε u) ≤ (L + ε) ^ 2 := by
        intro u hu
        rw [(hηε_deriv u hu).deriv]
        have hscale : gNormSq M (η (σ u)) (((L + ε) / w (σ u)) • deriv η (σ u)) =
            ((L + ε) / w (σ u)) ^ 2 * gNormSq M (η (σ u)) (deriv η (σ u)) := by
          unfold gNormSq
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          ring
        change gNormSq M (η (σ u)) (((L + ε) / w (σ u)) • deriv η (σ u)) ≤ _
        rw [hscale]
        have hgn_nn : 0 ≤ gNormSq M (η (σ u)) (deriv η (σ u)) := by unfold gNormSq; positivity
        have hgn_le_w : Real.sqrt (gNormSq M (η (σ u)) (deriv η (σ u))) ≤ w (σ u) := by
          dsimp only [w, gNorm]
          rw [clamp01_of_mem (hσ_Icc u hu)]
          linarith
        have hsq_le : gNormSq M (η (σ u)) (deriv η (σ u)) ≤ (w (σ u)) ^ 2 := by
          rw [← Real.sq_sqrt hgn_nn]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgn_le_w 2
        have hw_pos : 0 < w (σ u) := lt_of_lt_of_le hε (hw_ge (σ u))
        calc ((L + ε) / w (σ u)) ^ 2 * gNormSq M (η (σ u)) (deriv η (σ u))
            ≤ ((L + ε) / w (σ u)) ^ 2 * (w (σ u)) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
          _ = (L + ε) ^ 2 := by field_simp [hw_pos.ne']
      have hηε_cont : ContinuousOn ηε (Set.Icc (0 : ℝ) 1) := fun u hu =>
        (hηε_C1.1 u hu).continuousAt.continuousWithinAt
      have hsq_cont : ContinuousOn (fun u => gNormSq M (ηε u) (deriv ηε u)) (Set.Icc (0 : ℝ) 1) := by
        have ha : ContinuousOn (fun u => M.warp ((ηε u).1, (ηε u).2.1)) (Set.Icc (0 : ℝ) 1) :=
          M.smooth.continuous.continuousOn.comp
            ((continuous_fst.continuousOn.comp hηε_cont (fun _ _ => Set.mem_univ _)).prodMk
              ((continuous_fst.comp continuous_snd).continuousOn.comp hηε_cont (fun _ _ => Set.mem_univ _)))
            (fun _ _ => Set.mem_univ _)
        exact (((continuous_fst.continuousOn.comp hηε_C1.2 (fun _ _ => Set.mem_univ _)).pow 2).add
          (((continuous_fst.comp continuous_snd).continuousOn.comp hηε_C1.2 (fun _ _ => Set.mem_univ _)).pow 2)).add
          ((ha.pow 2).mul (((continuous_snd.comp continuous_snd).continuousOn.comp hηε_C1.2 (fun _ _ => Set.mem_univ _)).pow 2))
      have hint := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
        (hsq_cont.intervalIntegrable_of_Icc zero_le_one)
        ((continuous_const (y := (L + ε) ^ 2)).intervalIntegrable (μ := volume) 0 1) hpt
      simpa [curveEnergy] using hint
    have hE_ge := curveEnergy_ge_geoCurve B hh_pos.le hsmall hconv b z hηε_C1
      (by simp [ηε, hσ0, hη0]) (by simp [ηε, hσ1, hη1])
    have hnn_rem : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        (((deriv ηε s).1 - (deriv γ s).1) ^ 2 + ((deriv ηε s).2.1 - (deriv γ s).2.1) ^ 2) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)
    have hsq_le : (curveLength M γ) ^ 2 ≤ (L + ε) ^ 2 := by
      rw [curveLength_geoCurve_sq]
      linarith
    nlinarith
  -- Step 2: Explicit length bounds `h ≤ curveLength M γ ≤ h * M.warp b`.
  have hlen_hi : curveLength M γ ≤ h * M.warp b := by
    let fib : ℝ → T3Point := fun s => (b.1, b.2, z + h * s)
    have hfib_d : ∀ s : ℝ, HasDerivAt fib (0, 0, h) s := fun s =>
      let hz : HasDerivAt (fun r => z + h * r) h s :=
        (((hasDerivAt_id' s).const_mul h).const_add z).congr_deriv (by ring)
      (hasDerivAt_const s b.1).prodMk ((hasDerivAt_const s b.2).prodMk hz)
    have hfib_C1 : IsC1Curve fib := by
      have hd : deriv fib = fun _ => (0, 0, h) := funext fun s => (hfib_d s).deriv
      exact ⟨fun s _ => hd ▸ hfib_d s, hd ▸ continuousOn_const⟩
    have hfib_len : curveLength M fib = h * M.warp b := by
      have hd : deriv fib = fun _ => (0, 0, h) := funext fun s => (hfib_d s).deriv
      unfold curveLength gNorm gNormSq
      rw [hd]
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (M.warp ((fib s).1, (fib s).2.1)) ^ 2 * h ^ 2) =
          h * M.warp b := by
        intro s _
        have hsq : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (M.warp b) ^ 2 * h ^ 2 = (h * M.warp b) ^ 2 := by ring
        change Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (M.warp b) ^ 2 * h ^ 2) = h * M.warp b
        rw [hsq, Real.sqrt_sq (mul_nonneg hh_pos.le (M.pos b).le)]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    rw [← hfib_len]
    exact hlen_zero_class fib hfib_C1 (by simp [fib]) (by simp [fib])
  have hlen_lo : h ≤ curveLength M γ := by
    have hZ_int : ∫ s in (0 : ℝ)..1, (deriv γ s).2.2 = h := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2.2) (deriv γ s).2.2 s := by
        intro s hs; rw [Set.uIcc_of_le zero_le_one] at hs; exact (hγ_C1.1 s hs).snd.snd
      have hc : ContinuousOn (fun s => (deriv γ s).2.2) (Set.Icc (0 : ℝ) 1) :=
        (continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc zero_le_one)]
      simp [γ, hγ_end.1, hγ_end.2]
    have hle : ∫ s in (0 : ℝ)..1, (deriv γ s).2.2 ≤ curveLength M γ := by
      have hc1 : ContinuousOn (fun s => (deriv γ s).2.2) (Set.Icc (0 : ℝ) 1) :=
        (continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)
      have hc2 : ContinuousOn (fun s => gNorm M (γ s) (deriv γ s)) (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const (c := curveLength M γ)).congr fun s hs => by simpa [γ] using hγ_cs s hs
      refine intervalIntegral.integral_mono_on zero_le_one (hc1.intervalIntegrable_of_Icc zero_le_one)
        (hc2.intervalIntegrable_of_Icc zero_le_one) fun s _ => ?_
      unfold gNorm gNormSq
      have ha1 : 1 ≤ M.warp ((γ s).1, (γ s).2.1) := B.hwarp_ge _
      have hsq : ((deriv γ s).2.2) ^ 2 ≤
          (deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2 +
            (M.warp ((γ s).1, (γ s).2.1)) ^ 2 * ((deriv γ s).2.2) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (M.warp ((γ s).1, (γ s).2.1)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (deriv γ s).1, sq_nonneg (deriv γ s).2.1, sq_nonneg (deriv γ s).2.2]
      calc (deriv γ s).2.2 ≤ |(deriv γ s).2.2| := le_abs_self _
        _ = Real.sqrt (((deriv γ s).2.2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
    linarith
  -- Step 3: Non-zero homotopy classes `k ≠ (0, 0, 0)` strictly exceed `curveLength M γ`.
  have hlen_nonzero_class : ∀ (η : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
      IsC1Curve η → η 0 = (b.1, b.2, z) → η 1 = t3Shift (b.1, b.2, z + h) k →
      k ≠ (0, 0, 0) → curveLength M γ < curveLength M η := by
    intro η ⟨k1, k2, k3⟩ hη hη0 hη1 hk
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) := fun s hs =>
      (hη.1 s hs).continuousAt.continuousWithinAt
    have hgn_cont : ContinuousOn (fun s => gNorm M (η s) (deriv η s)) (Set.Icc (0 : ℝ) 1) := by
      have ha : ContinuousOn (fun s => M.warp ((η s).1, (η s).2.1)) (Set.Icc (0 : ℝ) 1) :=
        M.smooth.continuous.continuousOn.comp
          ((continuous_fst.continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _)).prodMk
            ((continuous_fst.comp continuous_snd).continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _)))
          (fun _ _ => Set.mem_univ _)
      have hsq : ContinuousOn (fun s => gNormSq M (η s) (deriv η s)) (Set.Icc (0 : ℝ) 1) :=
        (((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2).add
          (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2)).add
          ((ha.pow 2).mul (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).pow 2))
      exact Real.continuous_sqrt.continuousOn.comp hsq (fun _ _ => Set.mem_univ _)
    have hlen_lt_2pi_sub : curveLength M γ < 2 * Real.pi - h := by
      have h1 : h * M.warp b ≤ h * B.Amax := mul_le_mul_of_nonneg_left (B.hwarp_le b) hh_pos.le
      linarith
    have hlen_lt_2pi : curveLength M γ < 2 * Real.pi := by linarith
    by_cases hk1 : k1 ≠ 0
    · have hint : ∫ s in (0 : ℝ)..1, (deriv η s).1 = 2 * Real.pi * (k1 : ℝ) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).1) (deriv η s).1 s := fun s hs =>
          (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).fst
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc zero_le_one)]
        simp [hη0, hη1, t3Shift]
      have hge : |2 * Real.pi * (k1 : ℝ)| ≤ curveLength M η := by
        rw [← hint]
        calc |∫ s in (0 : ℝ)..1, (deriv η s).1|
            = ‖∫ s in (0 : ℝ)..1, (deriv η s).1‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).1‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ curveLength M η := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc zero_le_one)
                (hgn_cont.intervalIntegrable_of_Icc zero_le_one) fun s _ => ?_
              rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (by unfold gNormSq; nlinarith [sq_nonneg (deriv η s).2.1, sq_nonneg (M.warp ((η s).1, (η s).2.1) * (deriv η s).2.2)])
      have hk1_ge : (1 : ℝ) ≤ |(k1 : ℝ)| := by
        have : 1 ≤ |k1| := Int.one_le_abs hk1
        exact_mod_cast this
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hge
      nlinarith [Real.pi_pos]
    · have hk1 : k1 = 0 := not_ne_iff.mp hk1
      by_cases hk2 : k2 ≠ 0
      · have hint : ∫ s in (0 : ℝ)..1, (deriv η s).2.1 = 2 * Real.pi * (k2 : ℝ) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.1) (deriv η s).2.1 s := fun s hs =>
            (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.fst
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc zero_le_one)]
          simp [hη0, hη1, t3Shift]
        have hge : |2 * Real.pi * (k2 : ℝ)| ≤ curveLength M η := by
          rw [← hint]
          calc |∫ s in (0 : ℝ)..1, (deriv η s).2.1|
              = ‖∫ s in (0 : ℝ)..1, (deriv η s).2.1‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).2.1‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
            _ ≤ curveLength M η := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc zero_le_one)
                  (hgn_cont.intervalIntegrable_of_Icc zero_le_one) fun s _ => ?_
                rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
                exact Real.sqrt_le_sqrt (by unfold gNormSq; nlinarith [sq_nonneg (deriv η s).1, sq_nonneg (M.warp ((η s).1, (η s).2.1) * (deriv η s).2.2)])
        have hk2_ge : (1 : ℝ) ≤ |(k2 : ℝ)| := by
          have : 1 ≤ |k2| := Int.one_le_abs hk2
          exact_mod_cast this
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hge
        nlinarith [Real.pi_pos]
      · have hk2 : k2 = 0 := not_ne_iff.mp hk2
        have hk3 : k3 ≠ 0 := by intro h3; exact hk (by subst hk1 hk2 h3; rfl)
        have hint : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = h + 2 * Real.pi * (k3 : ℝ) := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := fun s hs =>
            (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc zero_le_one)]
          simp [hη0, hη1, t3Shift]
          ring
        have hge : |h + 2 * Real.pi * (k3 : ℝ)| ≤ curveLength M η := by
          rw [← hint]
          calc |∫ s in (0 : ℝ)..1, (deriv η s).2.2|
              = ‖∫ s in (0 : ℝ)..1, (deriv η s).2.2‖ := (Real.norm_eq_abs _).symm
            _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).2.2‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
            _ ≤ curveLength M η := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc zero_le_one)
                  (hgn_cont.intervalIntegrable_of_Icc zero_le_one) fun s _ => ?_
                rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
                refine Real.sqrt_le_sqrt ?_
                unfold gNormSq
                have ha1 : 1 ≤ M.warp ((η s).1, (η s).2.1) := B.hwarp_ge _
                have h1 : (1 : ℝ) ≤ (M.warp ((η s).1, (η s).2.1)) ^ 2 := by nlinarith
                nlinarith [sq_nonneg (deriv η s).1, sq_nonneg (deriv η s).2.1, sq_nonneg (deriv η s).2.2]
        have hk3_ge : (1 : ℝ) ≤ |(k3 : ℝ)| := by
          have : 1 ≤ |k3| := Int.one_le_abs hk3
          exact_mod_cast this
        have htri : 2 * Real.pi - h ≤ |h + 2 * Real.pi * (k3 : ℝ)| := by
          have h1 : 2 * Real.pi ≤ |2 * Real.pi * (k3 : ℝ)| := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          have h2 := abs_add_le (h + 2 * Real.pi * (k3 : ℝ)) (-h)
          simp only [add_neg_cancel_comm, abs_neg, abs_of_pos hh_pos] at h2
          linarith
        linarith
  -- Step 4: Assemble `IsShortestGeodesic` and strict uniqueness!
  have hshort_geo : IsShortestGeodesic M (b.1, b.2, z) (b.1, b.2, z + h) γ := by
    refine ⟨hγ_C1, hγ_end.1, ⟨(0, 0, 0), by simp [γ, t3Shift, hγ_end.2]⟩, hγ_cs, ?_⟩
    intro η k hη hη0 hη1
    by_cases hk : k = (0, 0, 0)
    · rw [hk] at hη1
      simp only [t3Shift, Int.cast_zero, mul_zero, add_zero] at hη1
      exact hlen_zero_class η hη hη0 hη1
    · exact (hlen_nonzero_class η k hη hη0 hη1 hk).le
  refine ⟨⟨hshort_geo, ?_⟩, hlen_lo, hlen_hi⟩
  -- Uniqueness: any other `IsShortestGeodesic η` agrees with `γ` on `[0, 1]`.
  intro η ⟨hη_C1, hη0, ⟨k₀, hη1⟩, hη_cs, hη_min⟩
  have hlen_eq : curveLength M η = curveLength M γ :=
    le_antisymm (hη_min γ (0, 0, 0) hγ_C1 hγ_end.1 (by simp [γ, t3Shift, hγ_end.2]))
      (hshort_geo.2.2.2.2 η k₀ hη_C1 hη0 hη1)
  have hk0 : k₀ = (0, 0, 0) := by
    by_contra hne
    have hlt := hlen_nonzero_class η k₀ hη_C1 hη0 hη1 hne
    linarith
  rw [hk0] at hη1
  simp only [t3Shift, Int.cast_zero, mul_zero, add_zero] at hη1
  have hEη_eq : curveEnergy M η = curveEnergy M γ := by
    have hLη_nn : 0 ≤ curveLength M η := by
      rw [← hη_cs 0 ⟨le_rfl, zero_le_one⟩]; exact Real.sqrt_nonneg _
    have h1 : curveEnergy M η = (curveLength M η) ^ 2 := by
      unfold curveEnergy
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1, gNormSq M (η s) (deriv η s) = (curveLength M η) ^ 2 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hnn : 0 ≤ gNormSq M (η s) (deriv η s) := by unfold gNormSq; positivity
        rw [← hη_cs s hs, gNorm, Real.sq_sqrt hnn]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    rw [h1, hlen_eq, curveLength_geoCurve_sq]
  -- Base components match on `[0, 1]` because `∫₀¹ ‖Bη' - Bγ'‖² = 0`!
  have hE_strict := curveEnergy_ge_geoCurve B hh_pos.le hsmall hconv b z hη_C1 hη0 hη1
  have hbase_int_zero : ∫ s in (0 : ℝ)..1,
      (((deriv η s).1 - (deriv γ s).1) ^ 2 + ((deriv η s).2.1 - (deriv γ s).2.1) ^ 2) = 0 := by
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..1,
        (((deriv η s).1 - (deriv γ s).1) ^ 2 + ((deriv η s).2.1 - (deriv γ s).2.1) ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity
    linarith
  have hbase_d_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (deriv η s).1 = (deriv γ s).1 ∧ (deriv η s).2.1 = (deriv γ s).2.1 := by
    let sqFn : ℝ → ℝ := fun s =>
      ((deriv η s).1 - (deriv γ s).1) ^ 2 + ((deriv η s).2.1 - (deriv γ s).2.1) ^ 2
    have hsq_cont : ContinuousOn sqFn (Set.Icc (0 : ℝ) 1) :=
      (((continuous_fst.continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).sub
        (continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _))).pow 2).add
      ((((continuous_fst.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).sub
        ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _))).pow 2)
    have hsq_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, sqFn s = 0 := by
      intro s hs
      by_contra hne
      have hpos : 0 < sqFn s := lt_of_le_of_ne (by dsimp only [sqFn]; positivity) (Ne.symm hne)
      -- By continuity on `[0, 1]`, `sqFn > sqFn s / 2` on an interval of positive width inside `[0, 1]`, giving positive integral!
      have hnhds : sqFn ⁻¹' Ioi (sqFn s / 2) ∈ 𝓝[Set.Icc (0 : ℝ) 1] s :=
        hsq_cont s hs (Ioi_mem_nhds (half_lt_self hpos))
      rw [Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨δ, hδ, hball⟩ := hnhds
      let a' : ℝ := max 0 (s - δ / 2)
      let b' : ℝ := min 1 (s + δ / 2)
      have hab' : a' < b' := by
        dsimp only [a', b']
        have := hs.1; have := hs.2
        simp only [lt_min_iff, max_lt_iff]
        exact ⟨⟨zero_lt_one, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      have hsub_Icc : Set.Icc a' b' ⊆ Set.Icc (0 : ℝ) 1 := fun t ht =>
        ⟨le_trans (le_max_left _ _) ht.1, le_trans ht.2 (min_le_left _ _)⟩
      have hsub_val : ∀ t ∈ Set.Icc a' b', sqFn s / 2 ≤ sqFn t := by
        intro t ht
        have hmem : t ∈ Metric.ball s δ ∩ Set.Icc (0 : ℝ) 1 := by
          refine ⟨?_, hsub_Icc ht⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          have h1 : s - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
          have h2 : t ≤ s + δ / 2 := le_trans ht.2 (min_le_right _ _)
          constructor <;> linarith
        exact le_of_lt (hball hmem)
      have hpart1 : 0 ≤ ∫ t in (0 : ℝ)..a', sqFn t :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ => by dsimp only [sqFn]; positivity
      have hpart3 : 0 ≤ ∫ t in b'..(1 : ℝ), sqFn t :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ => by dsimp only [sqFn]; positivity
      have hpart2 : (b' - a') * (sqFn s / 2) ≤ ∫ t in a'..b', sqFn t := by
        have h := intervalIntegral.integral_mono_on (a := a') (b := b') (μ := volume) hab'.le
          ((continuous_const (y := sqFn s / 2)).intervalIntegrable (μ := volume) a' b')
          ((hsq_cont.mono hsub_Icc).intervalIntegrable_of_Icc hab'.le) hsub_val
        simpa [smul_eq_mul, mul_div_assoc] using h
      have hsum1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hsq_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 (le_trans hab'.le (min_le_left _ _))⟩)).intervalIntegrable_of_Icc (le_max_left _ _))
        ((hsq_cont.mono hsub_Icc).intervalIntegrable_of_Icc hab'.le)
      have hsum2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hsq_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩)).intervalIntegrable_of_Icc (le_trans (le_max_left _ _) hab'.le))
        ((hsq_cont.mono (fun t ht => ⟨le_trans (le_trans (le_max_left _ _) hab'.le) ht.1, ht.2⟩)).intervalIntegrable_of_Icc (min_le_left _ _))
      have hpos_int : 0 < (b' - a') * (sqFn s / 2) := mul_pos (sub_pos.mpr hab') (half_pos hpos)
      linarith
    intro s hs
    have h0 := hsq_zero s hs
    dsimp only [sqFn] at h0
    have h1 : (deriv η s).1 - (deriv γ s).1 = 0 := by nlinarith [sq_nonneg ((deriv η s).2.1 - (deriv γ s).2.1)]
    have h2 : (deriv η s).2.1 - (deriv γ s).2.1 = 0 := by nlinarith [sq_nonneg ((deriv η s).1 - (deriv γ s).1)]
    exact ⟨by linarith, by linarith⟩
  have hconst_sub : ∀ (f g : ℝ → ℝ) (df dg : ℝ → ℝ),
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (df t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (dg t) t) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, df t = dg t) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, f s - g s = f 0 - g 0 := by
    intro f g df dg hf hg hdeq s hs
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun t ht => (HasDerivAt.sub (hf t ht) (hg t ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have hd : HasDerivWithinAt (fun r => f r - g r) (df t - dg t) (Set.Icc (0 : ℝ) 1) t :=
          (HasDerivAt.sub (hf t ht) (hg t ht)).hasDerivWithinAt
        change fderivWithin ℝ (fun r => f r - g r) (Set.Icc (0 : ℝ) 1) t = 0
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp [hdeq t ht])
      hs ⟨le_rfl, zero_le_one⟩
  have hbase_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, (η s).1 = (γ s).1 ∧ (η s).2.1 = (γ s).2.1 := by
    intro s hs
    have h1 : (η s).1 - (γ s).1 = (η 0).1 - (γ 0).1 :=
      hconst_sub (fun r => (η r).1) (fun r => (γ r).1) (fun r => (deriv η r).1) (fun r => (deriv γ r).1)
        (fun t ht => (hη_C1.1 t ht).fst) (fun t ht => (hγ_C1.1 t ht).fst)
        (fun t ht => (hbase_d_zero t ht).1) s hs
    have h2 : (η s).2.1 - (γ s).2.1 = (η 0).2.1 - (γ 0).2.1 :=
      hconst_sub (fun r => (η r).2.1) (fun r => (γ r).2.1) (fun r => (deriv η r).2.1) (fun r => (deriv γ r).2.1)
        (fun t ht => (hη_C1.1 t ht).snd.fst) (fun t ht => (hγ_C1.1 t ht).snd.fst)
        (fun t ht => (hbase_d_zero t ht).2) s hs
    simp only [γ, hη0, hγ_end.1] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Fiber component also matches on `[0, 1]` because `(deriv η s).2.2` matches `(deriv γ s).2.2`!
  have hZ_d_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv η s).2.2 = (deriv γ s).2.2 := by
    -- By constant speed, `(deriv η s).2.2 ^ 2 = (deriv γ s).2.2 ^ 2` for every `s ∈ [0, 1]`,
    -- and `(deriv γ s).2.2 > 0` everywhere, so either `(deriv η s).2.2 = (deriv γ s).2.2` everywhere
    -- or `-(deriv γ s).2.2` everywhere; integral `h > 0` forces `+`!
    have hsq_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ((deriv η s).2.2) ^ 2 = ((deriv γ s).2.2) ^ 2 := by
      intro s hs
      have h1 : gNormSq M (η s) (deriv η s) = gNormSq M (γ s) (deriv γ s) := by
        have hnn1 : 0 ≤ gNormSq M (η s) (deriv η s) := by unfold gNormSq; positivity
        have hnn2 : 0 ≤ gNormSq M (γ s) (deriv γ s) := by unfold gNormSq; positivity
        have hc1 := hη_cs s hs
        have hc2 := hγ_cs s hs
        unfold gNorm at hc1 hc2
        rw [← Real.sq_sqrt hnn1, ← Real.sq_sqrt hnn2, hc1, hc2, hlen_eq]
      unfold gNormSq at h1
      rw [(hbase_eq s hs).1, (hbase_eq s hs).2, (hbase_d_zero s hs).1, (hbase_d_zero s hs).2] at h1
      have ha_pos : 0 < (M.warp ((γ s).1, (γ s).2.1)) ^ 2 := pow_pos (M.pos _) 2
      exact mul_left_cancel₀ ha_pos.ne' (by linarith)
    have hγZ_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (deriv γ s).2.2 := by
      intro s _
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b z s).deriv]
      change 0 < angMom M h b (bvpFixed B hh_pos.le hsmall b) /
        (M.warp (evalPath b (bvpFixed B hh_pos.le hsmall b) s)) ^ 2
      have hJpos : 0 < angMom M h b (bvpFixed B hh_pos.le hsmall b) :=
        lt_of_lt_of_le hh_pos (angMom_bounds B hh_pos.le b _).1
      exact div_pos hJpos (pow_pos (M.pos _) 2)
    have hsign_const : (∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv η s).2.2 = (deriv γ s).2.2) ∨
        (∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv η s).2.2 = -(deriv γ s).2.2) := by
      by_cases h0 : (deriv η 0).2.2 = (deriv γ 0).2.2
      · left
        intro s hs
        by_contra hne
        have hneg : (deriv η s).2.2 = -(deriv γ s).2.2 := by
          have := hsq_eq s hs
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h | h
          · exact absurd h hne
          · exact h
        have hpos0 : 0 < (deriv η 0).2.2 := h0 ▸ hγZ_pos 0 ⟨le_rfl, zero_le_one⟩
        have hnegs : (deriv η s).2.2 < 0 := by linarith [hγZ_pos s hs]
        have hcont : ContinuousOn (fun t => (deriv η t).2.2) (Set.Icc (0 : ℝ) s) :=
          ((continuous_snd.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).mono
            (fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1 hcont ⟨hnegs.le, hpos0.le⟩
        have hcsq := hsq_eq c ⟨hc.1, le_trans hc.2 hs.2⟩
        dsimp only at hc0
        rw [hc0] at hcsq
        have hcp := hγZ_pos c ⟨hc.1, le_trans hc.2 hs.2⟩
        nlinarith
      · right
        have h0neg : (deriv η 0).2.2 = -(deriv γ 0).2.2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq 0 ⟨le_rfl, zero_le_one⟩) with h | h
          · exact absurd h h0
          · exact h
        intro s hs
        by_contra hne
        have hpos : (deriv η s).2.2 = (deriv γ s).2.2 := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq_eq s hs) with h | h
          · exact h
          · exact absurd h hne
        have hneg0 : (deriv η 0).2.2 < 0 := by linarith [hγZ_pos 0 ⟨le_rfl, zero_le_one⟩]
        have hposs : 0 < (deriv η s).2.2 := hpos ▸ hγZ_pos s hs
        have hcont : ContinuousOn (fun t => (deriv η t).2.2) (Set.Icc (0 : ℝ) s) :=
          ((continuous_snd.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).mono
            (fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩)
        obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hs.1 hcont ⟨hneg0.le, hposs.le⟩
        have hcsq := hsq_eq c ⟨hc.1, le_trans hc.2 hs.2⟩
        dsimp only at hc0
        rw [hc0] at hcsq
        have hcp := hγZ_pos c ⟨hc.1, le_trans hc.2 hs.2⟩
        nlinarith
    rcases hsign_const with hplus | hminus
    · exact hplus
    · exfalso
      have hZη : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = h := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := fun s hs =>
          (hη_C1.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_snd.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc zero_le_one)]
        simp [hη0, hη1]
      have hZγ : ∫ s in (0 : ℝ)..1, (deriv γ s).2.2 = h := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2.2) (deriv γ s).2.2 s := fun s hs =>
          (hγ_C1.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc zero_le_one)]
        simp [γ, hγ_end.1, hγ_end.2]
      have hneg_int : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = -(∫ s in (0 : ℝ)..1, (deriv γ s).2.2) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        exact hminus s hs
      linarith
  intro s hs
  have h3 : (η s).2.2 - (γ s).2.2 = (η 0).2.2 - (γ 0).2.2 :=
    hconst_sub (fun r => (η r).2.2) (fun r => (γ r).2.2) (fun r => (deriv η r).2.2) (fun r => (deriv γ r).2.2)
      (fun t ht => (hη_C1.1 t ht).snd.snd) (fun t ht => (hγ_C1.1 t ht).snd.snd)
      hZ_d_eq s hs
  simp only [γ, hη0, hγ_end.1] at h3
  exact Prod.ext (hbase_eq s hs).1 (Prod.ext (hbase_eq s hs).2 (by linarith))

/-! ## Metric Bounds, `unique_shortest_fiber_geodesic`, and `pursuit_velocity_asymptotic` -/

lemma exists_metricBounds_gekhtman (M : WarpedMetric) (hM : M.warp = gekhtmanWarp) :
    ∃ B : MetricBounds M, B.Amax = 2 := by
  obtain ⟨_, M1, M2, _, hM1_pos, hM2_pos, _, hgrad, hlip⟩ := warpedMetric_global_C2_bounds M
  refine ⟨{
    Amax := 2
    M1 := M1
    M2 := M2
    hA_ge := by norm_num
    hM1_pos := hM1_pos
    hM2_pos := hM2_pos
    hwarp_ge := fun b => hM ▸ gekhtmanWarp_ge_one b
    hwarp_le := fun b => hM ▸ gekhtmanWarp_le_two b
    hgrad_le := hgrad
    hwarp_lip := fun b₁ b₂ => (hlip b₁ b₂).1
    hgrad_lip := fun b₁ b₂ => ⟨(hlip b₁ b₂).2.1, (hlip b₁ b₂).2.2⟩ }, rfl⟩

/-- Threshold `N₀ ≥ 3` making `h = 2π / N` satisfy all three smallness conditions for `B`. -/
lemma exists_N0_for_bounds {M : WarpedMetric} (B : MetricBounds M) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let h : ℝ := 2 * Real.pi / (N : ℝ)
      0 < h ∧
      h ^ 2 * B.Kbvp ≤ 1 / 2 ∧
      h ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1 ∧
      h * (B.Amax + 1) < 2 * Real.pi := by
  have hK := B.Kbvp_pos
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  let C : ℝ := max (2 * B.Kbvp) (B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let N₀ : ℕ := max 3 (max (Nat.ceil (2 * Real.pi * Real.sqrt C) + 1) (Nat.ceil (B.Amax + 1) + 1))
  refine ⟨N₀, le_max_left _ _, fun N hN => ?_⟩
  intro h
  have hN3 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hh_pos : 0 < h := div_pos (by positivity) hNpos
  have hN_ge_C : 2 * Real.pi * Real.sqrt C ≤ (N : ℝ) := by
    have h1 : Nat.ceil (2 * Real.pi * Real.sqrt C) + 1 ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right 3 _)) hN
    have h2 : 2 * Real.pi * Real.sqrt C ≤ (Nat.ceil (2 * Real.pi * Real.sqrt C) : ℝ) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil (2 * Real.pi * Real.sqrt C) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hh_le_invC : h ^ 2 * C ≤ 1 := by
    have h1 : h ≤ 1 / Real.sqrt C := by
      dsimp only [h]
      rw [div_le_div_iff₀ hNpos (Real.sqrt_pos.mpr hC_pos)]
      linarith
    have hsq := pow_le_pow_left₀ hh_pos.le h1 2
    rw [show (1 / Real.sqrt C) ^ 2 = 1 / C by rw [div_pow, one_pow, Real.sq_sqrt hC_pos.le]] at hsq
    exact (le_div_iff₀ hC_pos).mp hsq |> fun h' => by linarith
  have hN_gt_A : B.Amax + 1 < (N : ℝ) := by
    have h1 : Nat.ceil (B.Amax + 1) + 1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right 3 _)) hN
    have h2 : B.Amax + 1 ≤ (Nat.ceil (B.Amax + 1) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (B.Amax + 1) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  refine ⟨hh_pos, ?_, ?_, ?_⟩
  · have h1 : h ^ 2 * (2 * B.Kbvp) ≤ h ^ 2 * C :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg h)
    linarith
  · have h1 : h ^ 2 * (B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2)) ≤ h ^ 2 * C :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg h)
    linarith
  · dsimp only [h]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hNpos]
    nlinarith [Real.pi_pos]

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
  obtain ⟨B, _⟩ := exists_metricBounds_gekhtman M hM
  obtain ⟨N₀, hN₀3, hN₀⟩ := exists_N0_for_bounds B
  refine ⟨N₀, hN₀3, fun N hN => ?_⟩
  intro h b z
  obtain ⟨hh_pos, hsmall, hconv, hshort⟩ := hN₀ N hN
  exact ⟨geoCurve B hh_pos.le hsmall b z,
    geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b z⟩

set_option maxHeartbeats 800000 in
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
  obtain ⟨B, hA2⟩ := exists_metricBounds_gekhtman M hM
  obtain ⟨N₀, hN₀3, hN₀⟩ := exists_N0_for_bounds B
  refine ⟨N₀, hN₀3, fun N hN => ?_⟩
  intro h δ hδ
  obtain ⟨hh_pos, hsmall, hconv, hshort⟩ := hN₀ N hN
  -- Choose `0 < ε ≤ 1/8` to make `C_err * exp(-1 / (2 x)) / x^6` sufficiently small on `(0, ε)`,
  -- using the relaxed exponential bound below.
  -- Using `exp(u) ≥ u^7 / 5040` for `u ≥ 0` (from `Real.sum_le_exp_of_nonneg` or `u^8`), even simpler:
  -- use `exp(-1/(2x)) / x^6 → 0` via `expNegInvGlue.tendsto_polynomial_inv_mul_zero`!
  let hmax : ℝ := max 1 h
  let C_err : ℝ := 60000 * hmax ^ 3 + 2000 * hmax + 100
  have hC_pos : 0 < C_err := by positivity
  -- Since `x ↦ (1 / x)^6 * exp(-1 / (2 x))` tends to `0` as `x → 0⁺`, choose `ε > 0`!
  have htend_x6 : Tendsto (fun x : ℝ => (1 / x) ^ 6 * Real.exp (-1 / (2 * x))) (𝓝[>] 0) (𝓝 0) := by
    have h1 := expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ 6 : Polynomial ℝ)
    have h2 : Tendsto (fun x : ℝ => (2 * x)⁻¹ ^ 6 * expNegInvGlue (2 * x)) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun x : ℝ => 2 * x) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp := h1.comp hmul
      simp only [Function.comp_def, Polynomial.eval_pow, Polynomial.eval_X] at hcomp
      exact hcomp
    have h3 := h2.const_mul (64 : ℝ)
    rw [mul_zero] at h3
    refine h3.congr' (mem_of_superset self_mem_nhdsWithin fun x hx => ?_)
    have hx_pos : 0 < x := hx
    change 64 * ((2 * x)⁻¹ ^ 6 * expNegInvGlue (2 * x)) = (1 / x) ^ 6 * Real.exp (-1 / (2 * x))
    simp only [expNegInvGlue, not_le.mpr (by linarith : 0 < 2 * x), ↓reduceIte, one_div]
    have harg2 : -(2 * x)⁻¹ = -1 / (2 * x) := by field_simp [hx_pos.ne']
    rw [harg2]
    field_simp [hx_pos.ne'] <;> ring
  have hev := htend_x6.eventually (gt_mem_nhds (div_pos (lt_min hδ (by norm_num : (0 : ℝ) < 1 / 100)) (by positivity : 0 < C_err * 64)))
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε₀, hε₀, hε₀_prop⟩ := hev
  let ε : ℝ := min (1 / 8) (min ε₀ (1 / (64 * hmax ^ 2 + 16)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min hε₀ (by positivity))
  refine ⟨ε, hε_pos, fun x y z γ hx0 hxε hγ_short => ?_⟩
  -- Uniqueness identifies `γ` with `γ₀ := geoCurve B hh_pos.le hsmall (x, y) z` on `[0, 1]`!
  let γ₀ := geoCurve B hh_pos.le hsmall (x, y) z
  have huniq := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort (x, y) z).1
  have hEqOn : Set.EqOn γ γ₀ (Set.Icc (0 : ℝ) 1) := huniq.2 γ hγ_short
  -- Therefore `deriv γ 0 = deriv γ₀ 0` (right derivative at `0`) and `curveLength M γ = curveLength M γ₀`!
  have hderiv0 : deriv γ 0 = deriv γ₀ 0 := by
    have h1 := (hγ_short.1.1 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    have h2 := ((geoCurve_isC1 B hh_pos.le hsmall (x, y) z).1 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    have h1' : HasDerivWithinAt γ₀ (deriv γ 0) (Set.Icc (0 : ℝ) 1) 0 :=
      h1.congr hEqOn.symm (hEqOn ⟨le_rfl, zero_le_one⟩).symm
    have hu := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
    have hf1 := h1'.hasFDerivWithinAt.fderivWithin hu
    have hf2 := h2.hasFDerivWithinAt.fderivWithin hu
    have hclm := hf1.symm.trans hf2
    have h1eq := congrArg (fun L => L (1 : ℝ)) hclm
    simpa using h1eq
  have hlen_eq : curveLength M γ = curveLength M γ₀ := by
    have h1 := huniq.1.2.2.2.2 γ (0, 0, 0) hγ_short.1 hγ_short.2.1 (by
      have := hEqOn ⟨zero_le_one, le_rfl⟩
      rw [this]
      dsimp only [γ₀]
      rw [(geoCurve_endpoints B hh_pos.le hsmall (x, y) z).2]
      simp [t3Shift])
    have h2 := hγ_short.2.2.2.2 γ₀ (0, 0, 0) (geoCurve_isC1 B hh_pos.le hsmall (x, y) z)
      (geoCurve_endpoints B hh_pos.le hsmall (x, y) z).1
      (by
        dsimp only [γ₀]
        rw [(geoCurve_endpoints B hh_pos.le hsmall (x, y) z).2]
        simp [t3Shift, h])
    exact le_antisymm h2 h1
  -- Now estimate `deriv γ₀ 0 / L₀ + (h / 2) * g` directly!
  let L₀ := curveLength M γ₀
  let g := baseGrad M.warp (x, y)
  let u := bvpFixed B hh_pos.le hsmall (x, y)
  let E := Real.exp (-1 / x)
  have hx18 : x < 1 / 8 := lt_of_lt_of_le hxε (min_le_left _ _)
  have hx12 : x < 1 / 2 := by linarith
  have hx_lt_ε0 : x < ε₀ := lt_of_lt_of_le hxε (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx_small_val : (1 / x) ^ 6 * Real.exp (-1 / (2 * x)) < min δ (1 / 100) / (C_err * 64) := by
    have hmem : x ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx0]
      exact hx_lt_ε0
    exact hε₀_prop ⟨hmem, hx0⟩
  have hE_le_half : E ≤ Real.exp (-1 / (2 * x)) := Real.exp_le_exp.mpr (by
    have h1 : 0 < 1 / (2 * x) := by positivity
    have h2 : -1 / x = -2 * (1 / (2 * x)) := by field_simp [hx0.ne'] <;> ring
    have h3 : -1 / (2 * x) = -(1 / (2 * x)) := by ring
    linarith only [h1, h2, h3])
  have hg_bounds : |g.1| ≤ 3 * E / x ^ 2 ∧ |g.2| ≤ E := by
    have h := abs_baseGrad_gekhtmanWarp_small (y := y) hx0 hx12
    simpa [g, hM, E] using h
  have hG_le : max |g.1| |g.2| ≤ 3 * E / x ^ 2 := by
    have hx2_le1 : x ^ 2 ≤ 1 := by nlinarith
    have hE_le : E ≤ 3 * E / x ^ 2 := by
      have h1 : E / 1 ≤ 3 * E / x ^ 2 :=
        div_le_div₀ (by positivity) (by linarith [Real.exp_pos (-1 / x)]) (sq_pos_of_pos hx0) hx2_le1
      simpa using h1
    exact max_le hg_bounds.1 (le_trans hg_bounds.2 hE_le)
  -- Step 1: Displacement `R = dist 0 u ≤ (1/4) h² * 2 * (3 E / x²) = (3/2) h² E / x² ≤ x / 2`!
  have hR_le : dist (0 : LoopSpace) u ≤ (3 / 2 : ℝ) * h ^ 2 * E / x ^ 2 := by
    have h1 := norm_bvpFixed_le B hh_pos.le hsmall (x, y)
    rw [hA2] at h1
    have h2 : (1 / 4 : ℝ) * h ^ 2 * 2 * max |g.1| |g.2| ≤ (3 / 2 : ℝ) * h ^ 2 * E / x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ (1 / 4 : ℝ) * h ^ 2 * 2)
      have hrew : (1 / 4 : ℝ) * h ^ 2 * 2 * (3 * E / x ^ 2) = (3 / 2 : ℝ) * h ^ 2 * E / x ^ 2 := by ring
      linarith only [hm, hrew]
    exact le_trans h1 h2
  have hR_le_half_x : dist (0 : LoopSpace) u ≤ x / 2 := by
    -- `E / x^3 ≤ (1 / x)^6 * exp(-1/(2x)) < (1/100) / (C_err * 64)`, easily giving `(3/2) h^2 E / x^2 ≤ x/2`.
    have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr (by linarith)
    have hpow : (1 / x) ^ 3 ≤ (1 / x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
    have h3 : E / x ^ 3 ≤ (1 / x) ^ 6 * Real.exp (-1 / (2 * x)) := by
      calc E / x ^ 3 = (1 / x) ^ 3 * E := by rw [div_pow, one_pow]; ring
        _ ≤ (1 / x) ^ 6 * Real.exp (-1 / (2 * x)) :=
            mul_le_mul hpow hE_le_half (Real.exp_pos _).le (by positivity)
    have hlt_small : E / x ^ 3 ≤ 1 / (100 * C_err) := by
      have h1 : min δ (1 / 100) / (C_err * 64) ≤ 1 / (100 * C_err) := by
        calc min δ (1 / 100) / (C_err * 64)
            ≤ (1 / 100) / (C_err * 64) := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
          _ ≤ 1 / (100 * C_err) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
      linarith
    have hh_le_hmax : h ^ 2 ≤ hmax ^ 2 := pow_le_pow_left₀ hh_pos.le (le_max_right 1 h) 2
    have hC_ge : 3 * hmax ^ 2 ≤ 100 * C_err := by
      dsimp only [C_err]
      have hm1 : (1 : ℝ) ≤ hmax := le_max_left 1 h
      nlinarith
    have hmul : (3 / 2 : ℝ) * h ^ 2 * (E / x ^ 3) ≤ 1 / 2 := by
      calc (3 / 2 : ℝ) * h ^ 2 * (E / x ^ 3)
          ≤ (3 / 2 : ℝ) * hmax ^ 2 * (1 / (100 * C_err)) :=
            mul_le_mul (by nlinarith) hlt_small (by positivity) (by positivity)
        _ ≤ (1 / 2 : ℝ) := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]
            linarith
    have hfin := mul_le_mul_of_nonneg_right hmul hx0.le
    have hlhs : (3 / 2 : ℝ) * h ^ 2 * (E / x ^ 3) * x = (3 / 2 : ℝ) * h ^ 2 * E / x ^ 2 := by
      field_simp [hx0.ne']
    linarith
  -- Every point `evalPath (x, y) u t` for `t ∈ [0, 1]` lies in `[x/2, 3x/2] × ℝ ⊂ (0, 1/2) × ℝ`!
  have hpath_in : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (evalPath (x, y) u t).1 ∈ Set.Icc (x / 2) (3 * x / 2) ∧
      |(evalPath (x, y) u t).1 - x| + |(evalPath (x, y) u t).2 - y| ≤ 2 * dist (0 : LoopSpace) u := by
    intro t _
    have hu_le : dist (0 : BasePoint) (u (clamp01 t)) ≤ dist (0 : LoopSpace) u :=
      ContinuousMap.dist_apply_le_dist (f := (0 : LoopSpace)) (g := u) (clamp01 t)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
      zero_sub, zero_sub, abs_neg, abs_neg] at hu_le
    have h1 : |(u (clamp01 t)).1| ≤ dist (0 : LoopSpace) u := le_trans (le_max_left _ _) hu_le
    have h2 : |(u (clamp01 t)).2| ≤ dist (0 : LoopSpace) u := le_trans (le_max_right _ _) hu_le
    have h1abs := abs_le.mp (le_trans h1 hR_le_half_x)
    refine ⟨⟨by simp [evalPath]; linarith, by simp [evalPath]; linarith⟩, ?_⟩
    simp only [evalPath, add_sub_cancel_left]
    linarith
  -- Step 2: Uniform bounds on `a(evalPath t) - 1`, `J - h`, `L₀ - h`, and `∇a(evalPath t) - g`.
  let E2 : ℝ := Real.exp (-1 / (2 * x))
  have hE32_le_E2 : Real.exp (-1 / (3 * x / 2)) ≤ E2 := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : 1 / (2 * x) ≤ 1 / (3 * x / 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [neg_div, neg_div]
    linarith only [h1]
  have ha_close : ∀ t ∈ Set.Icc (0 : ℝ) 1, |M.warp (evalPath (x, y) u t) - 1| ≤ 2 * E2 := by
    intro t ht
    have hx_mem := (hpath_in t ht).1
    have ht0 : 0 < (evalPath (x, y) u t).1 := lt_of_lt_of_le (by linarith) hx_mem.1
    have ht1 : (evalPath (x, y) u t).1 < 1 / 2 := lt_of_le_of_lt hx_mem.2 (by linarith)
    rw [hM, gekhtmanWarp_eq_on_small ht0 ht1, add_sub_cancel_left, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hexp : Real.exp (-1 / (evalPath (x, y) u t).1) ≤ E2 := by
      refine le_trans (Real.exp_le_exp.mpr ?_) hE32_le_E2
      have h1 := one_div_le_one_div_of_le ht0 hx_mem.2
      rw [neg_div, neg_div]
      linarith only [h1]
    have hsin : |1 + (4 / 5 : ℝ) * Real.sin ((evalPath (x, y) u t).2 - 1 / (evalPath (x, y) u t).1)| ≤ 2 := by
      have h1 := Real.neg_one_le_sin ((evalPath (x, y) u t).2 - 1 / (evalPath (x, y) u t).1)
      have h2 := Real.sin_le_one ((evalPath (x, y) u t).2 - 1 / (evalPath (x, y) u t).1)
      rw [abs_le]
      constructor <;> linarith
    rw [mul_comm 2 E2]
    exact mul_le_mul hexp hsin (abs_nonneg _) (Real.exp_pos _).le
  have hJ_close : |(angMom M h (x, y) u) ^ 2 - h ^ 2| ≤ 160 * h ^ 2 * E2 := by
    have hI_close : |invA2Int M (x, y) u - 1| ≤ 6 * E2 := by
      have hsub_eq : invA2Int M (x, y) u - 1 =
          ∫ t in (0 : ℝ)..1, (1 / (M.warp (evalPath (x, y) u t)) ^ 2 - 1) := by
        have hc : Continuous (fun t => 1 / (M.warp (evalPath (x, y) u t)) ^ 2) :=
          continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath (x, y) u)).pow 2)
            (fun t => pow_ne_zero 2 (M.pos _).ne')
        have hsub := intervalIntegral.integral_sub
          (f := fun t => 1 / (M.warp (evalPath (x, y) u t)) ^ 2)
          (g := fun _ => (1 : ℝ))
          (hc.intervalIntegrable (μ := volume) 0 1)
          ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hsub
        exact hsub.symm
      rw [hsub_eq]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => 1 / (M.warp (evalPath (x, y) u t)) ^ 2 - 1)
        (C := 6 * E2) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          let a := M.warp (evalPath (x, y) u t)
          have ha1 : 1 ≤ a := B.hwarp_ge _
          have ha2 : a ≤ 2 := hA2 ▸ B.hwarp_le _
          have hrew : 1 / a ^ 2 - 1 = -(a - 1) * (a + 1) / a ^ 2 := by
            field_simp [(by linarith : a ≠ 0)] <;> ring
          rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_neg,
            abs_of_pos (by linarith : 0 < a + 1), abs_of_pos (by positivity : 0 < a ^ 2)]
          have hca : |a - 1| ≤ 2 * E2 := ha_close t ⟨ht.1.le, ht.2⟩
          have hdiv := div_le_self (by positivity : 0 ≤ |a - 1| * (a + 1)) (by nlinarith : (1 : ℝ) ≤ a ^ 2)
          nlinarith only [hca, hdiv, ha1, ha2, abs_nonneg (a - 1)]
      simpa [Real.norm_eq_abs] using hnorm
    have hI_lo : 1 / 4 ≤ invA2Int M (x, y) u := by
      have := (invA2Int_bounds B (x, y) u).1
      rw [hA2] at this; norm_num at this; exact this
    have hI_hi : invA2Int M (x, y) u ≤ 1 := (invA2Int_bounds B (x, y) u).2
    have hJ_diff : |angMom M h (x, y) u - h| ≤ 24 * h * E2 := by
      unfold angMom
      have hrew : h / invA2Int M (x, y) u - h = h * (1 - invA2Int M (x, y) u) / invA2Int M (x, y) u := by
        field_simp [(by linarith : invA2Int M (x, y) u ≠ 0)]
      rw [hrew, abs_div, abs_mul, abs_of_pos hh_pos, abs_sub_comm,
        abs_of_pos (by linarith : 0 < invA2Int M (x, y) u)]
      have h1 := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hI_close hh_pos.le)
        (by norm_num : (0 : ℝ) < 1 / 4) hI_lo
      linarith
    have hJ_sum : angMom M h (x, y) u + h ≤ 5 * h := by
      have := (angMom_bounds B hh_pos.le (x, y) u).2
      rw [hA2] at this; linarith
    have hfac : (angMom M h (x, y) u) ^ 2 - h ^ 2 =
        (angMom M h (x, y) u - h) * (angMom M h (x, y) u + h) := by ring
    have hJ_pos : 0 < angMom M h (x, y) u := lt_of_lt_of_le hh_pos (angMom_bounds B hh_pos.le (x, y) u).1
    rw [hfac, abs_mul, abs_of_pos (add_pos hJ_pos hh_pos)]
    have hm := mul_le_mul hJ_diff hJ_sum (add_pos hJ_pos hh_pos).le (by positivity)
    have hrew : 24 * h * E2 * (5 * h) = 120 * h ^ 2 * E2 := by ring
    have hnn : 0 ≤ h ^ 2 * E2 := by positivity
    change |angMom M h (x, y) u - h| * (angMom M h (x, y) u + h) ≤ 160 * h ^ 2 * E2
    linarith only [hm, hrew, hnn]
  have hL0_close : h ≤ L₀ ∧ L₀ ≤ h * (1 + 2 * E2) := by
    have hbd := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort (x, y) z).2
    have hwx : M.warp (x, y) ≤ 1 + 2 * E2 := by
      rw [hM, gekhtmanWarp_eq_on_small hx0 hx12]
      have hsin : 1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x) ≤ 2 := by
        linarith [Real.sin_le_one (y - 1 / x)]
      have h1 : E * (1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x)) ≤ E2 * 2 :=
        mul_le_mul hE_le_half hsin (by linarith [Real.neg_one_le_sin (y - 1 / x)]) (Real.exp_pos _).le
      linarith
    exact ⟨hbd.1, le_trans hbd.2 (mul_le_mul_of_nonneg_left hwx hh_pos.le)⟩
  -- Step 3: `bvpAccel M h (x, y) u t` is within `o(E)` of `h² g` uniformly on `t ∈ [0, 1]`!
  have hgrad_close : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(baseGrad M.warp (evalPath (x, y) u t)).1 - g.1| ≤ 960 * h ^ 2 * E2 / x ^ 6 * E ∧
      |(baseGrad M.warp (evalPath (x, y) u t)).2 - g.2| ≤ 960 * h ^ 2 * E2 / x ^ 6 * E := by
    intro t ht
    have hlip := baseGrad_gekhtmanWarp_lip_strip (x₁ := x / 2) (x₂ := 3 * x / 2)
      (b₁ := evalPath (x, y) u t) (b₂ := (x, y))
      (by linarith) (by linarith) (by linarith) (hpath_in t ht).1 ⟨by linarith, by linarith⟩
    have hdist_le : |(evalPath (x, y) u t).1 - x| + |(evalPath (x, y) u t).2 - y| ≤
        3 * h ^ 2 * E / x ^ 2 := by
      have hrew : 2 * ((3 / 2 : ℝ) * h ^ 2 * E / x ^ 2) = 3 * h ^ 2 * E / x ^ 2 := by ring
      linarith only [(hpath_in t ht).2, hR_le, hrew]
    have hL_le : 20 * Real.exp (-1 / (3 * x / 2)) / (x / 2) ^ 4 ≤ 320 * E2 / x ^ 4 := by
      have hpow : (x / 2) ^ 4 = x ^ 4 / 16 := by ring
      rw [hpow]
      have h1 : 20 * Real.exp (-1 / (3 * x / 2)) / (x ^ 4 / 16) = 320 * Real.exp (-1 / (3 * x / 2)) / x ^ 4 := by
        field_simp [hx0.ne'] <;> ring
      rw [h1]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE32_le_E2 (by norm_num)) (by positivity)
    have hprod_le : (20 * Real.exp (-1 / (3 * x / 2)) / (x / 2) ^ 4) *
        (|(evalPath (x, y) u t).1 - x| + |(evalPath (x, y) u t).2 - y|) ≤
        960 * h ^ 2 * E2 / x ^ 6 * E := by
      calc _ ≤ (320 * E2 / x ^ 4) * (3 * h ^ 2 * E / x ^ 2) :=
            mul_le_mul hL_le hdist_le (by positivity) (by positivity)
        _ = 960 * h ^ 2 * E2 / x ^ 6 * E := by field_simp [hx0.ne'] <;> ring
    dsimp only [g]
    rw [hM]
    exact ⟨le_trans hlip.1 hprod_le, le_trans hlip.2 hprod_le⟩
  -- Step 4: Combine into `(deriv γ₀ 0).k / L₀ + (h / 2) * g.k` for `k = 1, 2`!
  have hderiv0_eq : (deriv γ₀ 0).1 = -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h (x, y) u t).1) ∧
      (deriv γ₀ 0).2.1 = -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h (x, y) u t).2) := by
    rw [(hasDerivAt_geoCurve B hh_pos.le hsmall (x, y) z 0).deriv]
    exact ⟨greenScalarDeriv_zero _, greenScalarDeriv_zero _⟩
  have hcoord_final : ∀ (acc_k : ℝ → ℝ) (g_k : ℝ) (d0_k : ℝ),
      Continuous acc_k →
      d0_k = -(∫ t in (0 : ℝ)..1, (1 - t) * acc_k t) →
      |g_k| ≤ 3 * E / x ^ 2 →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |acc_k t - h ^ 2 * g_k| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E) →
      |d0_k / L₀ + (h / 2) * g_k| ≤ δ * E := by
    intro acc_k g_k d0_k hacc_c hd0 hg_k hacc_err
    have hint_half : ∫ t in (0 : ℝ)..1, (1 - t) * (h ^ 2 * g_k) = (h ^ 2 / 2) * g_k := by
      have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => -((1 - s) ^ 2 / 2) * (h ^ 2 * g_k)) ((1 - t) * (h ^ 2 * g_k)) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
          (hasDerivAt_id' t).const_sub (1 : ℝ)
        convert ((((h1.pow 2).div_const 2).neg).mul_const (h ^ 2 * g_k)) using 1 <;> ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1)]
      ring
    have hI_err : |d0_k + (h ^ 2 / 2) * g_k| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E := by
      have hsub_int : -(∫ t in (0 : ℝ)..1, (1 - t) * acc_k t) +
          ∫ t in (0 : ℝ)..1, (1 - t) * (h ^ 2 * g_k) =
          -(∫ t in (0 : ℝ)..1, (1 - t) * (acc_k t - h ^ 2 * g_k)) := by
        have hi : (∫ t in (0 : ℝ)..1, (1 - t) * acc_k t) -
            (∫ t in (0 : ℝ)..1, (1 - t) * (h ^ 2 * g_k)) =
            ∫ t in (0 : ℝ)..1, (1 - t) * (acc_k t - h ^ 2 * g_k) := by
          have hi1 : IntervalIntegrable (fun t => (1 - t) * acc_k t) volume 0 1 :=
            ((continuous_const.sub continuous_id).mul hacc_c).intervalIntegrable (μ := volume) 0 1
          have hi2 : IntervalIntegrable (fun t => (1 - t) * (h ^ 2 * g_k)) volume 0 1 :=
            ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable (μ := volume) 0 1
          rw [← intervalIntegral.integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun t _ => by ring
        linarith only [hi]
      rw [hd0, ← hint_half, hsub_int, abs_neg]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => (1 - t) * (acc_k t - h ^ 2 * g_k))
        (C := (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
          have h1 : 1 - t ≤ 1 := by linarith [ht.1]
          exact le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by rw [one_mul]; exact hacc_err t ⟨ht.1.le, ht.2⟩)
      simpa [Real.norm_eq_abs] using hnorm
    have hL0_pos : 0 < L₀ := lt_of_lt_of_le hh_pos hL0_close.1
    have hsplit : d0_k / L₀ + (h / 2) * g_k =
        (d0_k + (h ^ 2 / 2) * g_k) / L₀ + ((h / 2) * g_k) * ((L₀ - h) / L₀) := by
      field_simp [hL0_pos.ne'] <;> ring
    rw [hsplit]
    have htri := abs_add_le ((d0_k + (h ^ 2 / 2) * g_k) / L₀) (((h / 2) * g_k) * ((L₀ - h) / L₀))
    have hT1 : |(d0_k + (h ^ 2 / 2) * g_k) / L₀| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h * E := by
      rw [abs_div, abs_of_pos hL0_pos]
      calc |d0_k + (h ^ 2 / 2) * g_k| / L₀
          ≤ ((1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E) / h :=
            div_le_div₀ (by positivity) hI_err hh_pos hL0_close.1
        _ = (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h * E := by
            field_simp [hh_pos.ne']
    have hT2 : |((h / 2) * g_k) * ((L₀ - h) / L₀)| ≤ 3 * h * E2 / x ^ 2 * E := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h / 2), abs_div,
        abs_of_nonneg (sub_nonneg.mpr hL0_close.1), abs_of_pos hL0_pos]
      have hLh : (L₀ - h) / L₀ ≤ 2 * E2 := by
        calc (L₀ - h) / L₀ ≤ (h * (2 * E2)) / h :=
              div_le_div₀ (by positivity) (by linarith [hL0_close.2]) hh_pos hL0_close.1
          _ = 2 * E2 := mul_div_cancel_left₀ (2 * E2) hh_pos.ne'
      have h1 : (h / 2) * |g_k| ≤ (h / 2) * (3 * E / x ^ 2) :=
        mul_le_mul_of_nonneg_left hg_k (by positivity)
      have h2 := mul_le_mul h1 hLh (div_nonneg (sub_nonneg.mpr hL0_close.1) hL0_pos.le) (by positivity)
      have hrew : (h / 2) * (3 * E / x ^ 2) * (2 * E2) = 3 * h * E2 / x ^ 2 * E := by ring
      linarith only [h2, hrew]
    have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr (by linarith only [hx18])
    have hpow26 : E2 / x ^ 2 ≤ (1 / x) ^ 6 * E2 := by
      have hp : (1 / x) ^ 2 ≤ (1 / x) ^ 6 := pow_le_pow_right₀ h1x (by norm_num)
      calc E2 / x ^ 2 = (1 / x) ^ 2 * E2 := by rw [div_pow, one_pow]; ring
        _ ≤ (1 / x) ^ 6 * E2 := mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    have hpow6 : E2 / x ^ 6 = (1 / x) ^ 6 * E2 := by rw [div_pow, one_pow]; ring
    have hh_le : h ≤ hmax := le_max_right 1 h
    have hh3_le : h ^ 3 ≤ hmax ^ 3 := pow_le_pow_left₀ hh_pos.le hh_le 3
    have hsum_coeff : (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h + 3 * h * E2 / x ^ 2 ≤
        C_err * ((1 / x) ^ 6 * E2) := by
      have h1 : 1000 * h ^ 3 * (E2 / x ^ 6) ≤ 1000 * hmax ^ 3 * ((1 / x) ^ 6 * E2) := by
        rw [hpow6]
        exact mul_le_mul_of_nonneg_right (by linarith only [hh3_le]) (by positivity)
      have h2 : 1203 * h * (E2 / x ^ 2) ≤ 1203 * hmax * ((1 / x) ^ 6 * E2) :=
        mul_le_mul (by linarith only [hh_le]) hpow26 (by positivity) (by positivity)
      have h3 : 1000 * hmax ^ 3 + 1203 * hmax ≤ C_err := by
        dsimp only [C_err]
        have hm0 : 0 ≤ hmax := le_trans zero_le_one (le_max_left 1 h)
        have hm3 : 0 ≤ hmax ^ 3 := pow_nonneg hm0 3
        linarith only [hm0, hm3]
      have h4 : (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h + 3 * h * E2 / x ^ 2 =
          1000 * h ^ 3 * (E2 / x ^ 6) + 1203 * h * (E2 / x ^ 2) := by ring
      rw [h4]
      have h5 : (1000 * hmax ^ 3 + 1203 * hmax) * ((1 / x) ^ 6 * E2) ≤ C_err * ((1 / x) ^ 6 * E2) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith only [h1, h2, h5]
    have hC_lt_δ : C_err * ((1 / x) ^ 6 * E2) ≤ δ := by
      have h1 := mul_le_mul_of_nonneg_left hx_small_val.le hC_pos.le
      have h2 : C_err * (min δ (1 / 100) / (C_err * 64)) = min δ (1 / 100) / 64 := by
        field_simp [hC_pos.ne']
      have h3 : min δ (1 / 100) / 64 ≤ δ := by
        have h4 : min δ (1 / 100) ≤ δ := min_le_left _ _
        linarith only [h4, hδ]
      linarith only [h1, h2, h3]
    have htot : |(d0_k + (h ^ 2 / 2) * g_k) / L₀| + |((h / 2) * g_k) * ((L₀ - h) / L₀)| ≤ δ * E := by
      have h1 : ((1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h + 3 * h * E2 / x ^ 2) * E ≤
          (C_err * ((1 / x) ^ 6 * E2)) * E :=
        mul_le_mul_of_nonneg_right hsum_coeff (Real.exp_pos (-1 / x)).le
      have h2 : (C_err * ((1 / x) ^ 6 * E2)) * E ≤ δ * E :=
        mul_le_mul_of_nonneg_right hC_lt_δ (Real.exp_pos (-1 / x)).le
      linarith only [hT1, hT2, h1, h2]
    linarith only [htri, htot]
  -- Verify `hacc_err` for both coordinates!
  have hacc_err_both : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(bvpAccel M h (x, y) u t).1 - h ^ 2 * g.1| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E ∧
      |(bvpAccel M h (x, y) u t).2 - h ^ 2 * g.2| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E := by
    intro t ht
    let a := M.warp (evalPath (x, y) u t)
    let J := angMom M h (x, y) u
    have ha1 : 1 ≤ a := B.hwarp_ge _
    have ha2 : a ≤ 2 := hA2 ▸ B.hwarp_le _
    have ha_cl := ha_close t ht
    have hinv3 : |1 / a ^ 3 - 1| ≤ 14 * E2 := by
      have hrew : 1 / a ^ 3 - 1 = -(a - 1) * (a ^ 2 + a + 1) / a ^ 3 := by
        field_simp [(by linarith : a ≠ 0)] <;> ring
      rw [hrew, abs_div, abs_mul, abs_neg, abs_of_pos (by nlinarith : 0 < a ^ 2 + a + 1),
        abs_of_pos (by positivity : 0 < a ^ 3)]
      have hdiv := div_le_self (by positivity : 0 ≤ |a - 1| * (a ^ 2 + a + 1)) (one_le_pow₀ (n := 3) ha1)
      have ha_cl' : |a - 1| ≤ 2 * E2 := ha_cl
      have hpoly : a ^ 2 + a + 1 ≤ 7 := by nlinarith only [ha1, ha2]
      have hmul := mul_le_mul ha_cl' hpoly (by nlinarith only [ha1]) (by positivity)
      linarith only [hdiv, hmul]
    have hJ2_le : J ^ 2 ≤ 16 * h ^ 2 := by
      have h1 := (angMom_bounds B hh_pos.le (x, y) u).2
      rw [hA2] at h1
      have h0 : 0 ≤ J := le_trans hh_pos.le (angMom_bounds B hh_pos.le (x, y) u).1
      nlinarith
    have hcoeff_err : |J ^ 2 / a ^ 3 - h ^ 2| ≤ 384 * h ^ 2 * E2 := by
      have hrew : J ^ 2 / a ^ 3 - h ^ 2 = J ^ 2 * (1 / a ^ 3 - 1) + (J ^ 2 - h ^ 2) := by ring
      rw [hrew]
      have htri := abs_add_le (J ^ 2 * (1 / a ^ 3 - 1)) (J ^ 2 - h ^ 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg J)] at htri
      have h1 := mul_le_mul hJ2_le hinv3 (abs_nonneg _) (by positivity)
      linarith
    have hpt_helper : ∀ (gt g0 : ℝ), |g0| ≤ 3 * E / x ^ 2 →
        |gt - g0| ≤ 960 * h ^ 2 * E2 / x ^ 6 * E →
        |J ^ 2 * gt / a ^ 3 - h ^ 2 * g0| ≤ (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E := by
      intro gt g0 hg0 hgt
      have hE2_tiny : 384 * E2 ≤ 1 / 24 := by
        have h1x : (1 : ℝ) ≤ (1 / x) ^ 6 := one_le_pow₀ ((one_le_div hx0).mpr (by linarith))
        have h1 : E2 ≤ (1 / x) ^ 6 * E2 := by nlinarith [Real.exp_pos (-1 / (2 * x))]
        have h2 : min δ (1 / 100) / (C_err * 64) ≤ 1 / (100 * 64 * 100) := by
          have hC100 : (100 : ℝ) ≤ C_err := by
            dsimp only [C_err]
            have hm0 : 0 ≤ hmax := le_trans zero_le_one (le_max_left 1 h)
            have hm3 : 0 ≤ hmax ^ 3 := pow_nonneg hm0 3
            linarith only [hm0, hm3]
          calc min δ (1 / 100) / (C_err * 64)
              ≤ (1 / 100) / (100 * 64) :=
                div_le_div₀ (by norm_num) (min_le_right _ _) (by norm_num) (by linarith)
            _ = 1 / (100 * 64 * 100) := by norm_num
        linarith
      have hJa_le : J ^ 2 / a ^ 3 ≤ (25 / 24 : ℝ) * h ^ 2 := by
        have h1 := (abs_le.mp hcoeff_err).2
        have h2 : 384 * h ^ 2 * E2 ≤ (1 / 24 : ℝ) * h ^ 2 := by nlinarith [sq_nonneg h]
        linarith
      have hrew : J ^ 2 * gt / a ^ 3 - h ^ 2 * g0 =
          (J ^ 2 / a ^ 3) * (gt - g0) + (J ^ 2 / a ^ 3 - h ^ 2) * g0 := by ring
      rw [hrew]
      have htri := abs_add_le ((J ^ 2 / a ^ 3) * (gt - g0)) ((J ^ 2 / a ^ 3 - h ^ 2) * g0)
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ J ^ 2 / a ^ 3)] at htri
      have hT1 : (J ^ 2 / a ^ 3) * |gt - g0| ≤ 1000 * h ^ 4 * E2 / x ^ 6 * E := by
        have hm := mul_le_mul hJa_le hgt (abs_nonneg _) (by positivity)
        have hrew : (25 / 24 : ℝ) * h ^ 2 * (960 * h ^ 2 * E2 / x ^ 6 * E) =
            1000 * h ^ 4 * E2 / x ^ 6 * E := by ring
        linarith only [hm, hrew]
      have hT2 : |J ^ 2 / a ^ 3 - h ^ 2| * |g0| ≤ 1152 * h ^ 2 * E2 / x ^ 2 * E := by
        have hm := mul_le_mul hcoeff_err hg0 (abs_nonneg _) (by positivity)
        have hrew : 384 * h ^ 2 * E2 * (3 * E / x ^ 2) = 1152 * h ^ 2 * E2 / x ^ 2 * E := by ring
        linarith only [hm, hrew]
      have hnn : 0 ≤ h ^ 2 * E2 / x ^ 2 * E := by positivity
      have hdiff_nn : 1152 * h ^ 2 * E2 / x ^ 2 * E ≤ 1200 * h ^ 2 * E2 / x ^ 2 * E := by
        have hsub : 1200 * h ^ 2 * E2 / x ^ 2 * E - 1152 * h ^ 2 * E2 / x ^ 2 * E =
            48 * (h ^ 2 * E2 / x ^ 2 * E) := by ring
        linarith only [hsub, hnn]
      have hrew_rhs : (1000 * h ^ 2 * E2 / x ^ 6 + 1200 * E2 / x ^ 2) * h ^ 2 * E =
          1000 * h ^ 4 * E2 / x ^ 6 * E + 1200 * h ^ 2 * E2 / x ^ 2 * E := by ring
      linarith only [htri, hT1, hT2, hdiff_nn, hrew_rhs]
    have hgc := hgrad_close t ht
    have hE_le : E ≤ 3 * E / x ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx18]
      have h1 := div_le_div₀ (by positivity) (by linarith [Real.exp_pos (-1 / x)] : E ≤ 3 * E) (sq_pos_of_pos hx0) hx2
      simpa using h1
    exact ⟨hpt_helper _ _ hg_bounds.1 hgc.1, hpt_helper _ _ (le_trans hg_bounds.2 hE_le) hgc.2⟩
  rw [hderiv0, hlen_eq]
  have hE_le : E ≤ 3 * E / x ^ 2 := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx18]
    have h1 := div_le_div₀ (by positivity) (by linarith [Real.exp_pos (-1 / x)] : E ≤ 3 * E) (sq_pos_of_pos hx0) hx2
    simpa using h1
  exact ⟨hcoord_final (fun t => (bvpAccel M h (x, y) u t).1) g.1 (deriv γ₀ 0).1
      (continuous_fst.comp (continuous_bvpAccel M h (x, y) u)) hderiv0_eq.1
      hg_bounds.1 (fun t ht => (hacc_err_both t ht).1),
    hcoord_final (fun t => (bvpAccel M h (x, y) u t).2) g.2 (deriv γ₀ 0).2.1
      (continuous_snd.comp (continuous_bvpAccel M h (x, y) u)) hderiv0_eq.2
      (le_trans hg_bounds.2 hE_le) (fun t ht => (hacc_err_both t ht).2)⟩

/-! ## Global Lipschitz Pursuit Velocity Field `pursuitVel` -/

/-- Initial tangent `(1 / L) • γ'(0)` of `geoCurve` at base point `b`, independent of `z`.
It is unit for `h > 0` and zero for `h = 0`. -/
noncomputable def pursuitVel {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) : T3Point :=
  let γ := geoCurve B hh hsmall b 0
  (1 / curveLength M γ) • deriv γ 0

/-- For `0 < h`, `hsmall`, `hconv`, `hshort`, each `pursuitVel` component has absolute value ≤ 1. -/
lemma pursuitVel_norm_le_one {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh_pos : 0 < h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : h ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    (hshort : h * (B.Amax + 1) < 2 * Real.pi) (b : BasePoint) :
    |(pursuitVel B hh_pos.le hsmall b).1| ≤ 1 ∧
      |(pursuitVel B hh_pos.le hsmall b).2.1| ≤ 1 ∧
      |(pursuitVel B hh_pos.le hsmall b).2.2| ≤ 1 := by
  let γ := geoCurve B hh_pos.le hsmall b 0
  have hcs := geoCurve_const_speed B hh_pos.le hsmall b 0 0 ⟨le_rfl, zero_le_one⟩
  have hL_pos : 0 < curveLength M γ :=
    lt_of_lt_of_le hh_pos (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b 0).2.1
  have hsq : gNormSq M (γ 0) (deriv γ 0) = (curveLength M γ) ^ 2 := by
    unfold gNorm at hcs
    have hnn : 0 ≤ gNormSq M (γ 0) (deriv γ 0) := by unfold gNormSq; positivity
    rw [← hcs, Real.sq_sqrt hnn]
  have ha1 : 1 ≤ (M.warp ((γ 0).1, (γ 0).2.1)) ^ 2 := by
    have := B.hwarp_ge ((γ 0).1, (γ 0).2.1); nlinarith
  unfold gNormSq at hsq
  unfold pursuitVel
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_div]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul, abs_inv, abs_of_pos hL_pos, inv_mul_le_iff₀ hL_pos, mul_one]
    have h1 : |(deriv γ 0).1| ^ 2 ≤ (curveLength M γ) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (deriv γ 0).2.1, sq_nonneg (deriv γ 0).2.2]
    nlinarith [abs_nonneg (deriv γ 0).1]
  · rw [abs_mul, abs_inv, abs_of_pos hL_pos, inv_mul_le_iff₀ hL_pos, mul_one]
    have h1 : |(deriv γ 0).2.1| ^ 2 ≤ (curveLength M γ) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (deriv γ 0).1, sq_nonneg (deriv γ 0).2.2]
    nlinarith [abs_nonneg (deriv γ 0).2.1]
  · rw [abs_mul, abs_inv, abs_of_pos hL_pos, inv_mul_le_iff₀ hL_pos, mul_one]
    have h1 : |(deriv γ 0).2.2| ^ 2 ≤ (curveLength M γ) ^ 2 := by
      rw [sq_abs]; nlinarith [sq_nonneg (deriv γ 0).1, sq_nonneg (deriv γ 0).2.1, sq_nonneg (deriv γ 0).2.2]
    nlinarith [abs_nonneg (deriv γ 0).2.2]

/-- `pursuitVel` is independent of the fiber shift `z` (`geoCurve ... b z` is just `geoCurve ... b 0`
shifted by `(0, 0, z)`). -/
lemma pursuitVel_eq_for_any_z {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh : 0 ≤ h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2) (b : BasePoint) (z : ℝ) :
    (1 / curveLength M (geoCurve B hh hsmall b z)) • deriv (geoCurve B hh hsmall b z) 0 =
      pursuitVel B hh hsmall b := by
  have hd_eq : ∀ s : ℝ, deriv (geoCurve B hh hsmall b z) s = deriv (geoCurve B hh hsmall b 0) s := by
    intro s
    rw [(hasDerivAt_geoCurve B hh hsmall b z s).deriv, (hasDerivAt_geoCurve B hh hsmall b 0 s).deriv]
  have hlen_eq : curveLength M (geoCurve B hh hsmall b z) = curveLength M (geoCurve B hh hsmall b 0) := by
    unfold curveLength gNorm gNormSq
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hd_eq s]
    rfl
  unfold pursuitVel
  rw [hlen_eq, hd_eq 0]

set_option maxHeartbeats 1600000 in
/-- Global Lipschitz continuity of `b ↦ pursuitVel B hh hsmall b` on `BasePoint` (hence on `T3Point`). -/
lemma pursuitVel_lipschitz {M : WarpedMetric} (B : MetricBounds M) {h : ℝ}
    (hh_pos : 0 < h) (hsmall : h ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : h ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    (hshort : h * (B.Amax + 1) < 2 * Real.pi) :
    ∃ K : ℝ≥0, LipschitzWith K (fun p : T3Point => pursuitVel B hh_pos.le hsmall (p.1, p.2.1)) := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hM1_nn : 0 ≤ B.M1 := B.hM1_pos.le
  have hM2_nn : 0 ≤ B.M2 := B.hM2_pos.le
  have hK_nn : 0 ≤ B.Kbvp := B.Kbvp_pos.le
  -- Bound `|deriv γ_b₁ 0 - deriv γ_b₂ 0|` and `|L(b₁) - L(b₂)|` linearly in `dist b₁ b₂`!
  let K_u : ℝ := 2 * h ^ 2 * B.Kbvp
  have hK_u_nn : 0 ≤ K_u := by positivity
  -- Step 1: Lipschitz bound on `u_b`, `J(b)`, `a(b)`, and `bvpAccel(b)`!
  have hlip_deriv : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ b₁ b₂ : BasePoint,
      |(deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).1 -
          (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).1| ≤ C₁ * dist b₁ b₂ ∧
      |(deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).2.1 -
          (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).2.1| ≤ C₁ * dist b₁ b₂ ∧
      |(deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).2.2 -
          (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).2.2| ≤ C₁ * dist b₁ b₂ := by
    let C1 : ℝ := (8 * h ^ 2 * B.Kbvp + 4 * h * B.Amax ^ 5 * B.M1 + 4 * h * B.Amax ^ 3 * B.M1) * (1 + K_u)
    refine ⟨C1, by positivity, fun b₁ b₂ => ?_⟩
    let u₁ := bvpFixed B hh_pos.le hsmall b₁
    let u₂ := bvpFixed B hh_pos.le hsmall b₂
    have hu_d : dist b₁ b₂ + dist u₁ u₂ ≤ (1 + K_u) * dist b₁ b₂ := by
      have := dist_bvpFixed_le B hh_pos.le hsmall b₁ b₂
      dsimp only [K_u]; linarith
    -- First two components: `-(∫₀¹ (1 - t) (acc₁ t - acc₂ t))`!
    -- Reuse the exact pointwise bound from `dist_bvpOp_le`? Even simpler: repeat the 10-line bound on `evalPath`!
    -- Actually `dist_bvpOp_le` already bounded `dist (bvpOp b₁ u₁) (bvpOp b₂ u₂)`, let's bound `acc₁ - acc₂` directly!
    have hpt_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(evalPath b₁ u₁ t).1 - (evalPath b₂ u₂ t).1| +
          |(evalPath b₁ u₁ t).2 - (evalPath b₂ u₂ t).2| ≤ 2 * (dist b₁ b₂ + dist u₁ u₂) := by
      intro t _
      have hb_d : |b₁.1 - b₂.1| ≤ dist b₁ b₂ ∧ |b₁.2 - b₂.2| ≤ dist b₁ b₂ := by
        have h : dist b₁ b₂ = max (dist b₁.1 b₂.1) (dist b₁.2 b₂.2) := Prod.dist_eq
        rw [Real.dist_eq, Real.dist_eq] at h
        exact ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _⟩
      have hu_le : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) ≤ dist u₁ u₂ :=
        ContinuousMap.dist_apply_le_dist (clamp01 t)
      have hu_d' : |(u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1| ≤ dist u₁ u₂ ∧
          |(u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2| ≤ dist u₁ u₂ := by
        have h : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) =
            max (dist (u₁ (clamp01 t)).1 (u₂ (clamp01 t)).1) (dist (u₁ (clamp01 t)).2 (u₂ (clamp01 t)).2) :=
          Prod.dist_eq
        rw [Real.dist_eq, Real.dist_eq] at h
        exact ⟨le_trans (h ▸ le_max_left _ _) hu_le, le_trans (h ▸ le_max_right _ _) hu_le⟩
      have h1 : |(b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1)| ≤ dist b₁ b₂ + dist u₁ u₂ := by
        rw [show (b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1) =
          (b₁.1 - b₂.1) + ((u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1) by ring]
        linarith [abs_add_le (b₁.1 - b₂.1) ((u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1)]
      have h2 : |(b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2)| ≤ dist b₁ b₂ + dist u₁ u₂ := by
        rw [show (b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2) =
          (b₁.2 - b₂.2) + ((u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2) by ring]
        linarith [abs_add_le (b₁.2 - b₂.2) ((u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2)]
      change |(b₁.1 + (u₁ (clamp01 t)).1) - (b₂.1 + (u₂ (clamp01 t)).1)| +
        |(b₁.2 + (u₁ (clamp01 t)).2) - (b₂.2 + (u₂ (clamp01 t)).2)| ≤ _
      linarith
    let d := dist b₁ b₂ + dist u₁ u₂
    have hd_nn : 0 ≤ d := add_nonneg dist_nonneg dist_nonneg
    have hI_diff : |invA2Int M b₁ u₁ - invA2Int M b₂ u₂| ≤ 4 * B.Amax * B.M1 * d := by
      have hc₁ : Continuous (fun t => 1 / (M.warp (evalPath b₁ u₁ t)) ^ 2) :=
        continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b₁ u₁)).pow 2)
          (fun t => pow_ne_zero 2 (M.pos _).ne')
      have hc₂ : Continuous (fun t => 1 / (M.warp (evalPath b₂ u₂ t)) ^ 2) :=
        continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b₂ u₂)).pow 2)
          (fun t => pow_ne_zero 2 (M.pos _).ne')
      unfold invA2Int
      rw [← intervalIntegral.integral_sub (hc₁.intervalIntegrable 0 1) (hc₂.intervalIntegrable 0 1)]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => 1 / (M.warp (evalPath b₁ u₁ t)) ^ 2 - 1 / (M.warp (evalPath b₂ u₂ t)) ^ 2)
        (C := 4 * B.Amax * B.M1 * d) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          let a₁ := M.warp (evalPath b₁ u₁ t); let a₂ := M.warp (evalPath b₂ u₂ t)
          have ha₁ : 1 ≤ a₁ := B.hwarp_ge _; have ha₂ : 1 ≤ a₂ := B.hwarp_ge _
          have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le _; have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le _
          have hda : |a₁ - a₂| ≤ 2 * B.M1 * d := by
            have := B.hwarp_lip (evalPath b₁ u₁ t) (evalPath b₂ u₂ t)
            have := hpt_dist t ⟨ht.1.le, ht.2⟩
            nlinarith [B.hM1_pos]
          have hrew : 1 / a₁ ^ 2 - 1 / a₂ ^ 2 = (a₂ - a₁) * (a₁ + a₂) / (a₁ ^ 2 * a₂ ^ 2) := by
            field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
          rw [Real.norm_eq_abs, hrew, abs_div, abs_mul, abs_sub_comm,
            abs_of_pos (by linarith : 0 < a₁ + a₂), abs_of_pos (by positivity : 0 < a₁ ^ 2 * a₂ ^ 2)]
          have hdiv := div_le_self (by positivity : 0 ≤ |a₁ - a₂| * (a₁ + a₂))
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) ha₁) (one_le_pow₀ (n := 2) ha₂))
          have hnum := mul_le_mul hda (by linarith : a₁ + a₂ ≤ 2 * B.Amax) (by linarith) (by positivity)
          linarith
      simpa [Real.norm_eq_abs] using hnorm
    have hJ_diff : |angMom M h b₁ u₁ - angMom M h b₂ u₂| ≤ 4 * h * B.Amax ^ 5 * B.M1 * d := by
      obtain ⟨hI1_lo, _⟩ := invA2Int_bounds B b₁ u₁
      obtain ⟨hI2_lo, _⟩ := invA2Int_bounds B b₂ u₂
      have hI1_pos : 0 < invA2Int M b₁ u₁ := lt_of_lt_of_le (by positivity) hI1_lo
      have hI2_pos : 0 < invA2Int M b₂ u₂ := lt_of_lt_of_le (by positivity) hI2_lo
      unfold angMom
      have hrew : h / invA2Int M b₁ u₁ - h / invA2Int M b₂ u₂ =
          h * (invA2Int M b₂ u₂ - invA2Int M b₁ u₁) / (invA2Int M b₁ u₁ * invA2Int M b₂ u₂) := by
        field_simp [hI1_pos.ne', hI2_pos.ne']
      rw [hrew, abs_div, abs_mul, abs_of_pos hh_pos, abs_sub_comm, abs_of_pos (mul_pos hI1_pos hI2_pos)]
      have hden_ge : 1 / B.Amax ^ 4 ≤ invA2Int M b₁ u₁ * invA2Int M b₂ u₂ := by
        have hm := mul_le_mul hI1_lo hI2_lo (by positivity) hI1_pos.le
        have h4 : (1 / B.Amax ^ 2) * (1 / B.Amax ^ 2) = 1 / B.Amax ^ 4 := by field_simp [hA.ne'] <;> ring
        linarith
      calc h * |invA2Int M b₁ u₁ - invA2Int M b₂ u₂| / (invA2Int M b₁ u₁ * invA2Int M b₂ u₂)
          ≤ h * (4 * B.Amax * B.M1 * d) / (1 / B.Amax ^ 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hI_diff hh_pos.le) (by positivity) hden_ge
        _ = 4 * h * B.Amax ^ 5 * B.M1 * d := by field_simp [hA.ne'] <;> ring
    have hJ_sq_diff : |(angMom M h b₁ u₁) ^ 2 - (angMom M h b₂ u₂) ^ 2| ≤ 8 * h ^ 2 * B.Amax ^ 7 * B.M1 * d := by
      have hJ1_nn : 0 ≤ angMom M h b₁ u₁ := le_trans hh_pos.le (angMom_bounds B hh_pos.le b₁ u₁).1
      have hJ2_nn : 0 ≤ angMom M h b₂ u₂ := le_trans hh_pos.le (angMom_bounds B hh_pos.le b₂ u₂).1
      have hJ1_hi := (angMom_bounds B hh_pos.le b₁ u₁).2
      have hJ2_hi := (angMom_bounds B hh_pos.le b₂ u₂).2
      rw [show (angMom M h b₁ u₁) ^ 2 - (angMom M h b₂ u₂) ^ 2 =
        (angMom M h b₁ u₁ - angMom M h b₂ u₂) * (angMom M h b₁ u₁ + angMom M h b₂ u₂) by ring,
        abs_mul, abs_of_nonneg (add_nonneg hJ1_nn hJ2_nn)]
      have hm := mul_le_mul hJ_diff (by linarith : angMom M h b₁ u₁ + angMom M h b₂ u₂ ≤ 2 * h * B.Amax ^ 2)
        (add_nonneg hJ1_nn hJ2_nn) (by positivity)
      linarith
    have haccel_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |(bvpAccel M h b₁ u₁ t).1 - (bvpAccel M h b₂ u₂ t).1| ≤ 8 * h ^ 2 * B.Kbvp * d ∧
        |(bvpAccel M h b₁ u₁ t).2 - (bvpAccel M h b₂ u₂ t).2| ≤ 8 * h ^ 2 * B.Kbvp * d := by
      intro t ht
      let p₁ := evalPath b₁ u₁ t; let p₂ := evalPath b₂ u₂ t
      let a₁ := M.warp p₁; let a₂ := M.warp p₂
      let J₁ := angMom M h b₁ u₁; let J₂ := angMom M h b₂ u₂
      have ha₁ : 1 ≤ a₁ := B.hwarp_ge p₁; have ha₂ : 1 ≤ a₂ := B.hwarp_ge p₂
      have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le p₁; have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le p₂
      have hJ₂_le : J₂ ^ 2 ≤ h ^ 2 * B.Amax ^ 4 := by
        have hsq := pow_le_pow_left₀ (le_trans hh_pos.le (angMom_bounds B hh_pos.le b₂ u₂).1)
          (angMom_bounds B hh_pos.le b₂ u₂).2 2
        calc J₂ ^ 2 ≤ (h * B.Amax ^ 2) ^ 2 := hsq
        _ = h ^ 2 * B.Amax ^ 4 := by ring
      have hda : |a₁ - a₂| ≤ 2 * B.M1 * d := by
        have := B.hwarp_lip p₁ p₂; have := hpt_dist t ht; nlinarith [B.hM1_pos]
      have ha3_diff : |1 / a₁ ^ 3 - 1 / a₂ ^ 3| ≤ 6 * B.Amax ^ 2 * B.M1 * d := by
        have hrew : 1 / a₁ ^ 3 - 1 / a₂ ^ 3 = (a₂ - a₁) * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2) / (a₁ ^ 3 * a₂ ^ 3) := by
          field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
        rw [hrew, abs_div, abs_mul, abs_sub_comm, abs_of_pos (by nlinarith : 0 < a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2),
          abs_of_pos (by positivity : 0 < a₁ ^ 3 * a₂ ^ 3)]
        have hden : (1 : ℝ) ≤ a₁ ^ 3 * a₂ ^ 3 :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 3) ha₁) (one_le_pow₀ (n := 3) ha₂)
        have hdiv := div_le_self (by positivity : 0 ≤ |a₁ - a₂| * (a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2)) hden
        have hnum := mul_le_mul hda (by nlinarith : a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 ≤ 3 * B.Amax ^ 2)
          (by nlinarith) (by positivity)
        linarith
      have hcoord : ∀ (g₁ g₂ : ℝ), |g₁| ≤ B.M1 → |g₂| ≤ B.M1 → |g₁ - g₂| ≤ 2 * B.M2 * d →
          |J₁ ^ 2 * g₁ / a₁ ^ 3 - J₂ ^ 2 * g₂ / a₂ ^ 3| ≤ 8 * h ^ 2 * B.Kbvp * d := by
        intro g₁ g₂ hg₁ hg₂ hgdiff
        have hsplit : J₁ ^ 2 * g₁ / a₁ ^ 3 - J₂ ^ 2 * g₂ / a₂ ^ 3 =
            ((J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3)) +
            (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3) + J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3)) := by
          field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
        rw [hsplit]
        have htri1 := abs_add_le ((J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3))
          (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3) + J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3))
        have htri2 := abs_add_le (J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3))
          (J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3))
        have ha1_3 : (1 : ℝ) ≤ a₁ ^ 3 := one_le_pow₀ ha₁
        have hT1 : |(J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3)| ≤ 8 * h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
          rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
          have hm := mul_le_mul hJ_sq_diff (le_trans (div_le_self (abs_nonneg _) ha1_3) hg₁) (by positivity) (by positivity)
          linarith
        have hT2 : |J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3)| ≤ 2 * h ^ 2 * B.Amax ^ 4 * B.M2 * d := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
          have hm := mul_le_mul hJ₂_le (le_trans (div_le_self (abs_nonneg _) ha1_3) hgdiff) (by positivity) (by positivity)
          linarith
        have hT3 : |J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3)| ≤ 6 * h ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have h1 := mul_le_mul hJ₂_le hg₂ (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul h1 ha3_diff (abs_nonneg _) (by positivity)
          linarith
        have hA6_le : B.Amax ^ 6 ≤ B.Amax ^ 7 := by
          have h1 := B.hA_ge
          have h6 : 0 ≤ B.Amax ^ 6 := by positivity
          nlinarith [pow_succ B.Amax 6]
        unfold MetricBounds.Kbvp
        have h1 : 6 * h ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d ≤ 6 * h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
          have h6nn : 0 ≤ 6 * h ^ 2 * B.M1 ^ 2 * d := by positivity
          nlinarith
        have : 0 ≤ h ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by positivity
        have : 0 ≤ h ^ 2 * B.Amax ^ 4 * B.M2 * d := by positivity
        linarith
      have hgl := B.hgrad_lip p₁ p₂; have hpt := hpt_dist t ht
      exact ⟨hcoord _ _ (B.hgrad_le p₁).1 (B.hgrad_le p₂).1 (by nlinarith [B.hM2_pos]),
             hcoord _ _ (B.hgrad_le p₁).2 (B.hgrad_le p₂).2 (by nlinarith [B.hM2_pos])⟩
    have hc1 := continuous_bvpAccel M h b₁ u₁
    have hc2 := continuous_bvpAccel M h b₂ u₂
    have hd1_eq : (deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).1 =
        -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h b₁ u₁ t).1) := by
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b₁ 0 0).deriv]; exact greenScalarDeriv_zero _
    have hd2_eq : (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).1 =
        -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h b₂ u₂ t).1) := by
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b₂ 0 0).deriv]; exact greenScalarDeriv_zero _
    have hd1y_eq : (deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).2.1 =
        -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h b₁ u₁ t).2) := by
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b₁ 0 0).deriv]; exact greenScalarDeriv_zero _
    have hd2y_eq : (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).2.1 =
        -(∫ t in (0 : ℝ)..1, (1 - t) * (bvpAccel M h b₂ u₂ t).2) := by
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b₂ 0 0).deriv]; exact greenScalarDeriv_zero _
    have hbase_bd : ∀ (f₁ f₂ : ℝ → ℝ), Continuous f₁ → Continuous f₂ →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, |f₁ t - f₂ t| ≤ 8 * h ^ 2 * B.Kbvp * d) →
        |-(∫ t in (0 : ℝ)..1, (1 - t) * f₁ t) - -(∫ t in (0 : ℝ)..1, (1 - t) * f₂ t)| ≤ C1 * dist b₁ b₂ := by
      intro f₁ f₂ hf₁ hf₂ hfb
      have hsub_int : -(∫ t in (0 : ℝ)..1, (1 - t) * f₁ t) - -(∫ t in (0 : ℝ)..1, (1 - t) * f₂ t) =
          -(∫ t in (0 : ℝ)..1, (1 - t) * (f₁ t - f₂ t)) := by
        have hi : (∫ t in (0 : ℝ)..1, (1 - t) * f₁ t) - (∫ t in (0 : ℝ)..1, (1 - t) * f₂ t) =
            ∫ t in (0 : ℝ)..1, (1 - t) * (f₁ t - f₂ t) := by
          have hi1 : IntervalIntegrable (fun t => (1 - t) * f₁ t) volume 0 1 :=
            ((continuous_const.sub continuous_id).mul hf₁).intervalIntegrable (μ := volume) 0 1
          have hi2 : IntervalIntegrable (fun t => (1 - t) * f₂ t) volume 0 1 :=
            ((continuous_const.sub continuous_id).mul hf₂).intervalIntegrable (μ := volume) 0 1
          rw [← intervalIntegral.integral_sub hi1 hi2]
          exact intervalIntegral.integral_congr fun t _ => by ring
        linarith only [hi]
      rw [hsub_int, abs_neg]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := fun t => (1 - t) * (f₁ t - f₂ t))
        (C := 8 * h ^ 2 * B.Kbvp * d) fun t ht => by
          rw [Set.uIoc_of_le zero_le_one] at ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [ht.2])]
          have h1 : 1 - t ≤ 1 := by linarith [ht.1]
          exact le_trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (by rw [one_mul]; exact hfb t ⟨ht.1.le, ht.2⟩)
      simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
      have hC1_ge : 8 * h ^ 2 * B.Kbvp * d ≤ C1 * dist b₁ b₂ := by
        dsimp only [C1]
        have h1 : 8 * h ^ 2 * B.Kbvp ≤ 8 * h ^ 2 * B.Kbvp + 4 * h * B.Amax ^ 5 * B.M1 + 4 * h * B.Amax ^ 3 * B.M1 := by
          have hn1 : 0 ≤ 4 * h * B.Amax ^ 5 * B.M1 := by positivity
          have hn2 : 0 ≤ 4 * h * B.Amax ^ 3 * B.M1 := by positivity
          linarith only [hn1, hn2]
        have h2 := mul_le_mul h1 hu_d hd_nn (by positivity)
        linarith only [h2]
      exact le_trans hnorm hC1_ge
    -- Third component: `J₁ / a(b₁)² - J₂ / a(b₂)²`!
    have hZ_bd : |(deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0).2.2 -
        (deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0).2.2| ≤ C1 * dist b₁ b₂ := by
      rw [(hasDerivAt_geoCurve B hh_pos.le hsmall b₁ 0 0).deriv,
        (hasDerivAt_geoCurve B hh_pos.le hsmall b₂ 0 0).deriv]
      change |angMom M h b₁ u₁ / (M.warp (evalPath b₁ u₁ 0)) ^ 2 -
        angMom M h b₂ u₂ / (M.warp (evalPath b₂ u₂ 0)) ^ 2| ≤ _
      let a₁ := M.warp (evalPath b₁ u₁ 0); let a₂ := M.warp (evalPath b₂ u₂ 0)
      have ha₁ : 1 ≤ a₁ := B.hwarp_ge _; have ha₂ : 1 ≤ a₂ := B.hwarp_ge _
      have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le _; have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le _
      have hda : |a₁ - a₂| ≤ 2 * B.M1 * d := by
        have := B.hwarp_lip (evalPath b₁ u₁ 0) (evalPath b₂ u₂ 0)
        have := hpt_dist 0 ⟨le_rfl, zero_le_one⟩
        nlinarith [B.hM1_pos]
      have ha2_diff : |1 / a₁ ^ 2 - 1 / a₂ ^ 2| ≤ 4 * B.Amax * B.M1 * d := by
        have hrew : 1 / a₁ ^ 2 - 1 / a₂ ^ 2 = (a₂ - a₁) * (a₁ + a₂) / (a₁ ^ 2 * a₂ ^ 2) := by
          field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
        rw [hrew, abs_div, abs_mul, abs_sub_comm, abs_of_pos (by linarith : 0 < a₁ + a₂),
          abs_of_pos (by positivity : 0 < a₁ ^ 2 * a₂ ^ 2)]
        have hdiv := div_le_self (by positivity : 0 ≤ |a₁ - a₂| * (a₁ + a₂))
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) ha₁) (one_le_pow₀ (n := 2) ha₂))
        have hm := mul_le_mul hda (by linarith : a₁ + a₂ ≤ 2 * B.Amax) (by linarith) (by positivity)
        linarith
      have hsplit : angMom M h b₁ u₁ / a₁ ^ 2 - angMom M h b₂ u₂ / a₂ ^ 2 =
          (angMom M h b₁ u₁ - angMom M h b₂ u₂) / a₁ ^ 2 +
          angMom M h b₂ u₂ * (1 / a₁ ^ 2 - 1 / a₂ ^ 2) := by
        field_simp [(by linarith : a₁ ≠ 0), (by linarith : a₂ ≠ 0)] <;> ring
      rw [hsplit]
      have htri := abs_add_le ((angMom M h b₁ u₁ - angMom M h b₂ u₂) / a₁ ^ 2)
        (angMom M h b₂ u₂ * (1 / a₁ ^ 2 - 1 / a₂ ^ 2))
      rw [abs_div, abs_of_pos (by positivity : 0 < a₁ ^ 2), abs_mul,
        abs_of_nonneg (le_trans hh_pos.le (angMom_bounds B hh_pos.le b₂ u₂).1)] at htri
      have hT1 : |angMom M h b₁ u₁ - angMom M h b₂ u₂| / a₁ ^ 2 ≤ 4 * h * B.Amax ^ 5 * B.M1 * d :=
        le_trans (div_le_self (abs_nonneg _) (by nlinarith)) hJ_diff
      have hT2 : angMom M h b₂ u₂ * |1 / a₁ ^ 2 - 1 / a₂ ^ 2| ≤ 4 * h * B.Amax ^ 3 * B.M1 * d := by
        have hm := mul_le_mul (angMom_bounds B hh_pos.le b₂ u₂).2 ha2_diff (abs_nonneg _) (by positivity)
        linarith
      have hC1_ge : (4 * h * B.Amax ^ 5 * B.M1 + 4 * h * B.Amax ^ 3 * B.M1) * d ≤ C1 * dist b₁ b₂ := by
        dsimp only [C1]
        have h1 : 4 * h * B.Amax ^ 5 * B.M1 + 4 * h * B.Amax ^ 3 * B.M1 ≤
            8 * h ^ 2 * B.Kbvp + 4 * h * B.Amax ^ 5 * B.M1 + 4 * h * B.Amax ^ 3 * B.M1 := by
          have hn : 0 ≤ 8 * h ^ 2 * B.Kbvp := by positivity
          linarith only [hn]
        have h2 := mul_le_mul h1 hu_d hd_nn (by positivity)
        linarith only [h2]
      linarith
    exact ⟨by rw [hd1_eq, hd2_eq]; exact hbase_bd _ _ (continuous_fst.comp hc1) (continuous_fst.comp hc2) (fun t ht => (haccel_d t ht).1),
           by rw [hd1y_eq, hd2y_eq]; exact hbase_bd _ _ (continuous_snd.comp hc1) (continuous_snd.comp hc2) (fun t ht => (haccel_d t ht).2),
           hZ_bd⟩
  obtain ⟨C1, hC1_nn, hC1⟩ := hlip_deriv
  -- Step 2: `L(b) = gNorm M (b, 0) (deriv γ_b 0)` is Lipschitz because `L(b) ≥ h > 0`!
  -- Specifically `|L₁ - L₂| = |L₁² - L₂²| / (L₁ + L₂) ≤ |L₁² - L₂²| / (2 h)`!
  have hlip_L : ∃ C_len : ℝ, 0 ≤ C_len ∧ ∀ b₁ b₂ : BasePoint,
      |curveLength M (geoCurve B hh_pos.le hsmall b₁ 0) -
          curveLength M (geoCurve B hh_pos.le hsmall b₂ 0)| ≤ C_len * dist b₁ b₂ := by
    let C_len : ℝ := (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * (B.Amax + 1)
    refine ⟨C_len, by positivity, fun b₁ b₂ => ?_⟩
    let L₁ := curveLength M (geoCurve B hh_pos.le hsmall b₁ 0)
    let L₂ := curveLength M (geoCurve B hh_pos.le hsmall b₂ 0)
    let v₁ := deriv (geoCurve B hh_pos.le hsmall b₁ 0) 0
    let v₂ := deriv (geoCurve B hh_pos.le hsmall b₂ 0) 0
    have hL1_lo : h ≤ L₁ := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₁ 0).2.1
    have hL2_lo : h ≤ L₂ := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₂ 0).2.1
    have hL1_hi : L₁ ≤ h * B.Amax := le_trans
      (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₁ 0).2.2
      (mul_le_mul_of_nonneg_left (B.hwarp_le b₁) hh_pos.le)
    have hL2_hi : L₂ ≤ h * B.Amax := le_trans
      (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₂ 0).2.2
      (mul_le_mul_of_nonneg_left (B.hwarp_le b₂) hh_pos.le)
    have hsq1 : L₁ ^ 2 = v₁.1 ^ 2 + v₁.2.1 ^ 2 + (M.warp b₁) ^ 2 * v₁.2.2 ^ 2 := by
      have hcs := geoCurve_const_speed B hh_pos.le hsmall b₁ 0 0 ⟨le_rfl, zero_le_one⟩
      have he0 := (geoCurve_endpoints B hh_pos.le hsmall b₁ 0).1
      have hnn : 0 ≤ gNormSq M (geoCurve B hh_pos.le hsmall b₁ 0 0) v₁ := by unfold gNormSq; positivity
      unfold gNorm at hcs
      dsimp only [L₁, v₁]
      rw [← hcs, Real.sq_sqrt hnn]
      simp [gNormSq, he0, v₁]
    have hsq2 : L₂ ^ 2 = v₂.1 ^ 2 + v₂.2.1 ^ 2 + (M.warp b₂) ^ 2 * v₂.2.2 ^ 2 := by
      have hcs := geoCurve_const_speed B hh_pos.le hsmall b₂ 0 0 ⟨le_rfl, zero_le_one⟩
      have he0 := (geoCurve_endpoints B hh_pos.le hsmall b₂ 0).1
      have hnn : 0 ≤ gNormSq M (geoCurve B hh_pos.le hsmall b₂ 0 0) v₂ := by unfold gNormSq; positivity
      unfold gNorm at hcs
      dsimp only [L₂, v₂]
      rw [← hcs, Real.sq_sqrt hnn]
      simp [gNormSq, he0, v₂]
    have hv1_bd : |v₁.1| ≤ L₁ ∧ |v₁.2.1| ≤ L₁ ∧ |v₁.2.2| ≤ L₁ := by
      have ha1 : 1 ≤ (M.warp b₁) ^ 2 := by have := B.hwarp_ge b₁; nlinarith
      refine ⟨?_, ?_, ?_⟩
      · have : |v₁.1| ^ 2 ≤ L₁ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₁.2.1, sq_nonneg v₁.2.2]
        nlinarith [abs_nonneg v₁.1]
      · have : |v₁.2.1| ^ 2 ≤ L₁ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₁.1, sq_nonneg v₁.2.2]
        nlinarith [abs_nonneg v₁.2.1]
      · have : |v₁.2.2| ^ 2 ≤ L₁ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₁.1, sq_nonneg v₁.2.1, sq_nonneg v₁.2.2]
        nlinarith [abs_nonneg v₁.2.2]
    have hv2_bd : |v₂.1| ≤ L₂ ∧ |v₂.2.1| ≤ L₂ ∧ |v₂.2.2| ≤ L₂ := by
      have ha2 : 1 ≤ (M.warp b₂) ^ 2 := by have := B.hwarp_ge b₂; nlinarith
      refine ⟨?_, ?_, ?_⟩
      · have : |v₂.1| ^ 2 ≤ L₂ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₂.2.1, sq_nonneg v₂.2.2]
        nlinarith [abs_nonneg v₂.1]
      · have : |v₂.2.1| ^ 2 ≤ L₂ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₂.1, sq_nonneg v₂.2.2]
        nlinarith [abs_nonneg v₂.2.1]
      · have : |v₂.2.2| ^ 2 ≤ L₂ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg v₂.1, sq_nonneg v₂.2.1, sq_nonneg v₂.2.2]
        nlinarith [abs_nonneg v₂.2.2]
    have hdiff_sq : |L₁ ^ 2 - L₂ ^ 2| ≤
        (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂ := by
      have hd := hC1 b₁ b₂
      have hsum_L : L₁ + L₂ ≤ 2 * h * B.Amax := by linarith
      have h1 : |v₁.1 ^ 2 - v₂.1 ^ 2| ≤ C1 * (2 * h * B.Amax) * dist b₁ b₂ := by
        rw [show v₁.1 ^ 2 - v₂.1 ^ 2 = (v₁.1 - v₂.1) * (v₁.1 + v₂.1) by ring, abs_mul]
        have hsum : |v₁.1 + v₂.1| ≤ 2 * h * B.Amax := by
          linarith [abs_add_le v₁.1 v₂.1, hv1_bd.1, hv2_bd.1]
        have hm := mul_le_mul hd.1 hsum (abs_nonneg _) (by positivity)
        linarith
      have h2 : |v₁.2.1 ^ 2 - v₂.2.1 ^ 2| ≤ C1 * (2 * h * B.Amax) * dist b₁ b₂ := by
        rw [show v₁.2.1 ^ 2 - v₂.2.1 ^ 2 = (v₁.2.1 - v₂.2.1) * (v₁.2.1 + v₂.2.1) by ring, abs_mul]
        have hsum : |v₁.2.1 + v₂.2.1| ≤ 2 * h * B.Amax := by
          linarith [abs_add_le v₁.2.1 v₂.2.1, hv1_bd.2.1, hv2_bd.2.1]
        have hm := mul_le_mul hd.2.1 hsum (abs_nonneg _) (by positivity)
        linarith
      have hda : |M.warp b₁ - M.warp b₂| ≤ 2 * B.M1 * dist b₁ b₂ := by
        have h := B.hwarp_lip b₁ b₂
        have hb : |b₁.1 - b₂.1| + |b₁.2 - b₂.2| ≤ 2 * dist b₁ b₂ := by
          have hd' : dist b₁ b₂ = max (dist b₁.1 b₂.1) (dist b₁.2 b₂.2) := Prod.dist_eq
          rw [Real.dist_eq, Real.dist_eq] at hd'
          linarith [hd' ▸ le_max_left |b₁.1 - b₂.1| |b₁.2 - b₂.2|, hd' ▸ le_max_right |b₁.1 - b₂.1| |b₁.2 - b₂.2|]
        nlinarith [B.hM1_pos]
      have h3 : |(M.warp b₁) ^ 2 * v₁.2.2 ^ 2 - (M.warp b₂) ^ 2 * v₂.2.2 ^ 2| ≤
          (2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂ := by
        have hsplit : (M.warp b₁) ^ 2 * v₁.2.2 ^ 2 - (M.warp b₂) ^ 2 * v₂.2.2 ^ 2 =
            (M.warp b₁) ^ 2 * (v₁.2.2 ^ 2 - v₂.2.2 ^ 2) +
            ((M.warp b₁) ^ 2 - (M.warp b₂) ^ 2) * v₂.2.2 ^ 2 := by ring
        rw [hsplit]
        have htri := abs_add_le ((M.warp b₁) ^ 2 * (v₁.2.2 ^ 2 - v₂.2.2 ^ 2))
          (((M.warp b₁) ^ 2 - (M.warp b₂) ^ 2) * v₂.2.2 ^ 2)
        have h3a : |(M.warp b₁) ^ 2 * (v₁.2.2 ^ 2 - v₂.2.2 ^ 2)| ≤
            B.Amax ^ 2 * (C1 * (2 * h * B.Amax) * dist b₁ b₂) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _),
            show v₁.2.2 ^ 2 - v₂.2.2 ^ 2 = (v₁.2.2 - v₂.2.2) * (v₁.2.2 + v₂.2.2) by ring, abs_mul]
          have ha_sq : (M.warp b₁) ^ 2 ≤ B.Amax ^ 2 := pow_le_pow_left₀ (M.pos _).le (B.hwarp_le _) 2
          have hsum : |v₁.2.2 + v₂.2.2| ≤ 2 * h * B.Amax := by
            linarith [abs_add_le v₁.2.2 v₂.2.2, hv1_bd.2.2, hv2_bd.2.2]
          have hm1 := mul_le_mul hd.2.2 hsum (abs_nonneg _) (by positivity)
          have hm2 := mul_le_mul ha_sq hm1 (by positivity) (by positivity)
          linarith
        have h3b : |((M.warp b₁) ^ 2 - (M.warp b₂) ^ 2) * v₂.2.2 ^ 2| ≤
            (4 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂ := by
          rw [abs_mul, show (M.warp b₁) ^ 2 - (M.warp b₂) ^ 2 = (M.warp b₁ - M.warp b₂) * (M.warp b₁ + M.warp b₂) by ring,
            abs_mul, abs_of_pos (add_pos (M.pos b₁) (M.pos b₂)), abs_of_nonneg (sq_nonneg v₂.2.2)]
          have hasum : M.warp b₁ + M.warp b₂ ≤ 2 * B.Amax := by linarith [B.hwarp_le b₁, B.hwarp_le b₂]
          have hv2_sq : v₂.2.2 ^ 2 ≤ (h * B.Amax) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hv2_bd.2.2 hL2_hi) 2
          have hm1 := mul_le_mul hda hasum (by linarith [M.pos b₁, M.pos b₂]) (by positivity)
          have hm2 := mul_le_mul hm1 hv2_sq (sq_nonneg v₂.2.2) (by positivity)
          have hrew : 2 * B.M1 * dist b₁ b₂ * (2 * B.Amax) * (h * B.Amax) ^ 2 =
              (2 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂ := by ring
          have hnn : 0 ≤ (2 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂ := by
            have := B.hM1_pos; positivity
          linarith
        have hnn : 0 ≤ B.Amax ^ 2 * (C1 * (2 * h * B.Amax) * dist b₁ b₂) := by positivity
        linarith
      rw [hsq1, hsq2]
      have hrew : (v₁.1 ^ 2 + v₁.2.1 ^ 2 + (M.warp b₁) ^ 2 * v₁.2.2 ^ 2) -
          (v₂.1 ^ 2 + v₂.2.1 ^ 2 + (M.warp b₂) ^ 2 * v₂.2.2 ^ 2) =
          (v₁.1 ^ 2 - v₂.1 ^ 2) + ((v₁.2.1 ^ 2 - v₂.2.1 ^ 2) +
            ((M.warp b₁) ^ 2 * v₁.2.2 ^ 2 - (M.warp b₂) ^ 2 * v₂.2.2 ^ 2)) := by ring
      rw [hrew]
      have ht1 := abs_add_le (v₁.1 ^ 2 - v₂.1 ^ 2)
        ((v₁.2.1 ^ 2 - v₂.2.1 ^ 2) + ((M.warp b₁) ^ 2 * v₁.2.2 ^ 2 - (M.warp b₂) ^ 2 * v₂.2.2 ^ 2))
      have ht2 := abs_add_le (v₁.2.1 ^ 2 - v₂.2.1 ^ 2)
        ((M.warp b₁) ^ 2 * v₁.2.2 ^ 2 - (M.warp b₂) ^ 2 * v₂.2.2 ^ 2)
      linarith
    have hLsum_ge : 2 * h ≤ L₁ + L₂ := by linarith
    have hL_div : |L₁ - L₂| = |L₁ ^ 2 - L₂ ^ 2| / (L₁ + L₂) := by
      have hfac : L₁ ^ 2 - L₂ ^ 2 = (L₁ - L₂) * (L₁ + L₂) := by ring
      rw [hfac, abs_mul, abs_of_pos (by linarith : 0 < L₁ + L₂),
        mul_div_cancel_right₀ _ (by linarith : L₁ + L₂ ≠ 0)]
    rw [hL_div]
    calc |L₁ ^ 2 - L₂ ^ 2| / (L₁ + L₂)
        ≤ ((2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * (2 * h * B.Amax) * dist b₁ b₂) / (2 * h) :=
          div_le_div₀ (by positivity) hdiff_sq (by positivity) hLsum_ge
      _ = (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * B.Amax * dist b₁ b₂ := by
          field_simp [hh_pos.ne']
      _ ≤ C_len * dist b₁ b₂ := by
          dsimp only [C_len]
          have hnn : 0 ≤ (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * dist b₁ b₂ := by
            have := B.hM1_pos
            positivity
          have hA_le : B.Amax ≤ B.Amax + 1 := by linarith
          have hm := mul_le_mul_of_nonneg_left hA_le hnn
          have hrew1 : (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * dist b₁ b₂ * B.Amax =
              (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * B.Amax * dist b₁ b₂ := by ring
          have hrew2 : (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * dist b₁ b₂ * (B.Amax + 1) =
              (2 * C1 + 2 * B.Amax ^ 2 * C1 + 4 * B.Amax ^ 2 * B.M1 * h) * (B.Amax + 1) * dist b₁ b₂ := by ring
          linarith only [hm, hrew1, hrew2]
  obtain ⟨C_len, hC_len_nn, hC_len⟩ := hlip_L
  -- Step 3: `v_b / L_b` is globally Lipschitz with constant `K = (C1 + C_len) / h`!
  let K_real : ℝ := (C1 + C_len) / h
  refine ⟨⟨K_real, by positivity⟩, LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_⟩
  let b₁ : BasePoint := (p₁.1, p₁.2.1)
  let b₂ : BasePoint := (p₂.1, p₂.2.1)
  have hb_le_p : dist b₁ b₂ ≤ dist p₁ p₂ := by
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  let L₁ := curveLength M (geoCurve B hh_pos.le hsmall b₁ 0)
  let L₂ := curveLength M (geoCurve B hh_pos.le hsmall b₂ 0)
  have hL1_lo : h ≤ L₁ := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₁ 0).2.1
  have hL2_lo : h ≤ L₂ := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort b₂ 0).2.1
  have hL1_pos : 0 < L₁ := lt_of_lt_of_le hh_pos hL1_lo
  have hL2_pos : 0 < L₂ := lt_of_lt_of_le hh_pos hL2_lo
  have hratio : ∀ (v₁ v₂ : ℝ), |v₁ - v₂| ≤ C1 * dist b₁ b₂ → |v₂ / L₂| ≤ 1 →
      |v₁ / L₁ - v₂ / L₂| ≤ K_real * dist p₁ p₂ := by
    intro v₁ v₂ hdv hv2
    have hsplit : v₁ / L₁ - v₂ / L₂ = (v₁ - v₂) / L₁ + (v₂ / L₂) * ((L₂ - L₁) / L₁) := by
      field_simp [hL1_pos.ne', hL2_pos.ne'] <;> ring
    rw [hsplit]
    have htri := abs_add_le ((v₁ - v₂) / L₁) ((v₂ / L₂) * ((L₂ - L₁) / L₁))
    rw [abs_div, abs_of_pos hL1_pos, abs_mul, abs_div (L₂ - L₁) L₁,
      abs_of_pos hL1_pos, abs_sub_comm L₂ L₁] at htri
    have hT1 : |v₁ - v₂| / L₁ ≤ (C1 / h) * dist b₁ b₂ := by
      calc |v₁ - v₂| / L₁ ≤ (C1 * dist b₁ b₂) / h := div_le_div₀ (by positivity) hdv hh_pos hL1_lo
        _ = (C1 / h) * dist b₁ b₂ := by ring
    have hT2 : |v₂ / L₂| * (|L₁ - L₂| / L₁) ≤ (C_len / h) * dist b₁ b₂ := by
      have h1 : |L₁ - L₂| / L₁ ≤ (C_len / h) * dist b₁ b₂ := by
        calc |L₁ - L₂| / L₁ ≤ (C_len * dist b₁ b₂) / h :=
              div_le_div₀ (by positivity) (hC_len b₁ b₂) hh_pos hL1_lo
          _ = (C_len / h) * dist b₁ b₂ := by ring
      have h2 := mul_le_mul hv2 h1 (by positivity) zero_le_one
      linarith
    have hsum : (C1 / h) * dist b₁ b₂ + (C_len / h) * dist b₁ b₂ = K_real * dist b₁ b₂ := by
      dsimp only [K_real]; ring
    have hmono := mul_le_mul_of_nonneg_left hb_le_p (by positivity : 0 ≤ K_real)
    linarith
  have hd := hC1 b₁ b₂
  have hnorm2 := pursuitVel_norm_le_one B hh_pos hsmall hconv hshort b₂
  change dist (pursuitVel B hh_pos.le hsmall b₁) (pursuitVel B hh_pos.le hsmall b₂) ≤ K_real * dist p₁ p₂
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold pursuitVel at hnorm2 ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, one_div] at hnorm2 ⊢
  simp_rw [← div_eq_inv_mul] at hnorm2 ⊢
  exact max_le (hratio _ _ hd.1 hnorm2.1) (max_le (hratio _ _ hd.2.1 hnorm2.2.1) (hratio _ _ hd.2.2 hnorm2.2.2))

end GekhtmanPursuit
