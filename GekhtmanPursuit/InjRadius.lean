/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit.GeodesicBVP

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Positive Shortest-Geodesic Uniqueness Radius for Smooth Warped Metrics on `T³`

Generalizes the Dirichlet Green's-operator geodesic BVP of `GeodesicBVP.lean` to arbitrary
close endpoint pairs `p = (b₀, z₀)` and `q' = (b₁, z₀ + Δz)` with signed fiber increment
`Δz ∈ ℝ`, proving global existence, energy minimization, and strict uniqueness of the
minimizing constant-speed geodesic segment on `(T³, M)` whenever `t3Dist M p q < r`.
Exports `exists_hasInjRadius`, certifying a positive shortest-geodesic uniqueness radius
(`HasInjRadius M r`; see the docstring of `HasInjRadius`) for every `MetricBounds M`.
-/

@[expose] public section

namespace GekhtmanPursuit

open scoped Topology NNReal
open MeasureTheory Filter Set

/-! ## Deck-Shift Invariance of `IsUniqueShortestGeodesic` -/

lemma t3Shift_add (p : T3Point) (k₁ k₂ : ℤ × ℤ × ℤ) :
    t3Shift (t3Shift p k₁) k₂ = t3Shift p (k₁.1 + k₂.1, k₁.2.1 + k₂.2.1, k₁.2.2 + k₂.2.2) := by
  unfold t3Shift
  ext <;> (push_cast; ring)

lemma isShortestGeodesic_t3Shift_right {M : WarpedMetric} {p q : T3Point}
    {k₀ : ℤ × ℤ × ℤ} {γ : ℝ → T3Point} :
    IsShortestGeodesic M p (t3Shift q k₀) γ ↔ IsShortestGeodesic M p q γ := by
  constructor
  · rintro ⟨hC1, h0, ⟨k, hk⟩, hcs, hmin⟩
    refine ⟨hC1, h0, ⟨(k₀.1 + k.1, k₀.2.1 + k.2.1, k₀.2.2 + k.2.2), ?_⟩, hcs, ?_⟩
    · rw [hk, t3Shift_add]
    · intro η m hη hη0 hη1
      refine hmin η (m.1 - k₀.1, m.2.1 - k₀.2.1, m.2.2 - k₀.2.2) hη hη0 ?_
      rw [hη1, t3Shift_add]
      congr 1
      ext <;> ring
  · rintro ⟨hC1, h0, ⟨k, hk⟩, hcs, hmin⟩
    refine ⟨hC1, h0, ⟨(k.1 - k₀.1, k.2.1 - k₀.2.1, k.2.2 - k₀.2.2), ?_⟩, hcs, ?_⟩
    · rw [hk, t3Shift_add]
      congr 1
      ext <;> ring
    · intro η m hη hη0 hη1
      refine hmin η (k₀.1 + m.1, k₀.2.1 + m.2.1, k₀.2.2 + m.2.2) hη hη0 ?_
      rw [hη1, t3Shift_add]

lemma isUniqueShortestGeodesic_t3Shift_right {M : WarpedMetric} {p q : T3Point}
    {k₀ : ℤ × ℤ × ℤ} {γ : ℝ → T3Point} :
    IsUniqueShortestGeodesic M p (t3Shift q k₀) γ ↔ IsUniqueShortestGeodesic M p q γ := by
  constructor
  · rintro ⟨hs, hu⟩
    exact ⟨isShortestGeodesic_t3Shift_right.mp hs,
      fun η hη => hu η (isShortestGeodesic_t3Shift_right.mpr hη)⟩
  · rintro ⟨hs, hu⟩
    exact ⟨isShortestGeodesic_t3Shift_right.mpr hs,
      fun η hη => hu η (isShortestGeodesic_t3Shift_right.mp hη)⟩

/-! ## Coordinate Displacement Lower Bound by Riemannian Length -/

/-- When `1 ≤ M.warp` everywhere, each lifted coordinate displacement along a `C¹` curve
is bounded above by its Riemannian length `curveLength M η`. -/
lemma coord_diff_le_curveLength {M : WarpedMetric} (B : MetricBounds M)
    {η : ℝ → T3Point} (hη : IsC1Curve η) :
    |(η 1).1 - (η 0).1| ≤ curveLength M η ∧
    |(η 1).2.1 - (η 0).2.1| ≤ curveLength M η ∧
    |(η 1).2.2 - (η 0).2.2| ≤ curveLength M η := by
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
  refine ⟨?_, ?_, ?_⟩
  · have hint : ∫ s in (0 : ℝ)..1, (deriv η s).1 = (η 1).1 - (η 0).1 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).1) (deriv η s).1 s := fun s hs =>
        (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).fst
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one)
    rw [← hint]
    calc |∫ s in (0 : ℝ)..1, (deriv η s).1|
        = ‖∫ s in (0 : ℝ)..1, (deriv η s).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).1‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ curveLength M η := by
          unfold curveLength
          refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            ((continuous_fst.continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)
            (hgn_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s _ => ?_
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by
            unfold gNormSq
            nlinarith [sq_nonneg (deriv η s).2.1,
              sq_nonneg (M.warp ((η s).1, (η s).2.1) * (deriv η s).2.2)])
  · have hint : ∫ s in (0 : ℝ)..1, (deriv η s).2.1 = (η 1).2.1 - (η 0).2.1 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.1) (deriv η s).2.1 s := fun s hs =>
        (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.fst
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one)
    rw [← hint]
    calc |∫ s in (0 : ℝ)..1, (deriv η s).2.1|
        = ‖∫ s in (0 : ℝ)..1, (deriv η s).2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).2.1‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ curveLength M η := by
          unfold curveLength
          refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            (((continuous_fst.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)
            (hgn_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s _ => ?_
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by
            unfold gNormSq
            nlinarith [sq_nonneg (deriv η s).1,
              sq_nonneg (M.warp ((η s).1, (η s).2.1) * (deriv η s).2.2)])
  · have hint : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = (η 1).2.2 - (η 0).2.2 := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := fun s hs =>
        (hη.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one)
    rw [← hint]
    calc |∫ s in (0 : ℝ)..1, (deriv η s).2.2|
        = ‖∫ s in (0 : ℝ)..1, (deriv η s).2.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv η s).2.2‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ curveLength M η := by
          unfold curveLength
          refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            (((continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)
            (hgn_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s _ => ?_
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          refine Real.sqrt_le_sqrt ?_
          unfold gNormSq
          have ha1 : 1 ≤ M.warp ((η s).1, (η s).2.1) := B.hwarp_ge _
          have h1 : (1 : ℝ) ≤ (M.warp ((η s).1, (η s).2.1)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg (deriv η s).1, sq_nonneg (deriv η s).2.1, sq_nonneg (deriv η s).2.2]

/-! ## General-Endpoint Geodesic BVP Contraction -/

private lemma hasDerivAt_warp_comp_gen (M : WarpedMetric) {p : ℝ → BasePoint} {v : BasePoint} {t : ℝ}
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

/-- Affine interpolation plus a continuous displacement `u : LoopSpace`.
It joins `b₀` to `b₁` when the endpoint displacements vanish. -/
noncomputable def evalPathGen (b₀ b₁ : BasePoint) (u : LoopSpace) (t : ℝ) : BasePoint :=
  ((1 - t) * b₀.1 + t * b₁.1 + (u (clamp01 t)).1,
   (1 - t) * b₀.2 + t * b₁.2 + (u (clamp01 t)).2)

lemma continuous_evalPathGen (b₀ b₁ : BasePoint) (u : LoopSpace) :
    Continuous (evalPathGen b₀ b₁ u) := by
  have hu : Continuous (fun t : ℝ => u (clamp01 t)) := u.continuous.comp continuous_clamp01
  refine ((((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).add (continuous_fst.comp hu)).prodMk ?_
  exact (((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)).add (continuous_snd.comp hu)

/-- Integral `∫₀¹ 1 / a(evalPathGen b₀ b₁ u t)² dt`. -/
noncomputable def invA2IntGen (M : WarpedMetric) (b₀ b₁ : BasePoint) (u : LoopSpace) : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2

/-- Conserved angular momentum `J(u) = Δz / ∫₀¹ a(evalPathGen b₀ b₁ u t)⁻² dt` for signed `Δz`. -/
noncomputable def angMomGen (M : WarpedMetric) (b₀ b₁ : BasePoint) (Δz : ℝ) (u : LoopSpace) : ℝ :=
  Δz / invA2IntGen M b₀ b₁ u

/-- Base geodesic acceleration `J² ∇a(p) / a(p)³` along `evalPathGen b₀ b₁ u`. -/
noncomputable def bvpAccelGen (M : WarpedMetric) (b₀ b₁ : BasePoint) (Δz : ℝ)
    (u : LoopSpace) (t : ℝ) : BasePoint :=
  let p := evalPathGen b₀ b₁ u t
  let a := M.warp p
  let J := angMomGen M b₀ b₁ Δz u
  let g := baseGrad M.warp p
  (J ^ 2 * g.1 / a ^ 3, J ^ 2 * g.2 / a ^ 3)

lemma continuous_bvpAccelGen (M : WarpedMetric) (b₀ b₁ : BasePoint) (Δz : ℝ) (u : LoopSpace) :
    Continuous (bvpAccelGen M b₀ b₁ Δz u) := by
  have hp : Continuous (evalPathGen b₀ b₁ u) := continuous_evalPathGen b₀ b₁ u
  have ha : Continuous (fun t => M.warp (evalPathGen b₀ b₁ u t)) := M.smooth.continuous.comp hp
  have hg : Continuous (fun t => baseGrad M.warp (evalPathGen b₀ b₁ u t)) :=
    (continuous_baseGrad M).comp hp
  have hane : ∀ t, (M.warp (evalPathGen b₀ b₁ u t)) ^ 3 ≠ 0 := fun t => pow_ne_zero 3 (M.pos _).ne'
  refine ((continuous_const.mul (continuous_fst.comp hg)).div (ha.pow 3) hane).prodMk ?_
  exact (continuous_const.mul (continuous_snd.comp hg)).div (ha.pow 3) hane

/-- General-endpoint Dirichlet Green’s operator on `LoopSpace`,
contractive under the smallness hypothesis of `bvpOpGen_contractingWith`. -/
noncomputable def bvpOpGen (M : WarpedMetric) (b₀ b₁ : BasePoint) (Δz : ℝ)
    (u : LoopSpace) : LoopSpace where
  toFun s := greenOp (bvpAccelGen M b₀ b₁ Δz u) s.1
  continuous_toFun :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenOp (continuous_bvpAccelGen M b₀ b₁ Δz u) s).continuousAt).comp
      continuous_subtype_val

lemma invA2IntGen_bounds {M : WarpedMetric} (B : MetricBounds M) (b₀ b₁ : BasePoint) (u : LoopSpace) :
    1 / B.Amax ^ 2 ≤ invA2IntGen M b₀ b₁ u ∧ invA2IntGen M b₀ b₁ u ≤ 1 := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hc : Continuous (fun t => 1 / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  unfold invA2IntGen
  constructor
  · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      ((continuous_const (y := 1 / B.Amax ^ 2)).intervalIntegrable (μ := volume) 0 1)
      (hc.intervalIntegrable (μ := volume) 0 1) fun t _ =>
        one_div_le_one_div_of_le (pow_pos (M.pos _) 2) (pow_le_pow_left₀ (M.pos _).le (B.hwarp_le _) 2)
    simpa using h
  · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      (hc.intervalIntegrable (μ := volume) 0 1)
      ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1) fun t _ => by
        have h1 : (1 : ℝ) ≤ (M.warp (evalPathGen b₀ b₁ u t)) ^ 2 := by
          have := B.hwarp_ge (evalPathGen b₀ b₁ u t)
          nlinarith
        exact (div_le_one (pow_pos (M.pos _) 2)).mpr h1
    simpa using h

lemma abs_angMomGen_le {M : WarpedMetric} (B : MetricBounds M) (b₀ b₁ : BasePoint)
    (Δz : ℝ) (u : LoopSpace) :
    |angMomGen M b₀ b₁ Δz u| ≤ |Δz| * B.Amax ^ 2 := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  obtain ⟨hlo, _⟩ := invA2IntGen_bounds B b₀ b₁ u
  have hIpos : 0 < invA2IntGen M b₀ b₁ u := lt_of_lt_of_le (by positivity) hlo
  unfold angMomGen
  rw [abs_div, abs_of_pos hIpos]
  calc |Δz| / invA2IntGen M b₀ b₁ u
      ≤ |Δz| / (1 / B.Amax ^ 2) := div_le_div_of_nonneg_left (abs_nonneg Δz) (by positivity) hlo
    _ = |Δz| * B.Amax ^ 2 := by field_simp [hA.ne']

set_option maxHeartbeats 800000 in
/-- Lipschitz bound for `bvpOpGen M b₀ b₁ Δz` on `LoopSpace` for arbitrary `(b₀, b₁)` and signed `Δz`. -/
lemma dist_bvpOpGen_le {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (Δz : ℝ) (u₁ u₂ : LoopSpace) :
    dist (bvpOpGen M b₀ b₁ Δz u₁) (bvpOpGen M b₀ b₁ Δz u₂) ≤ Δz ^ 2 * B.Kbvp * dist u₁ u₂ := by
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hM1_nn : 0 ≤ B.M1 := B.hM1_pos.le
  have hM2_nn : 0 ≤ B.M2 := B.hM2_pos.le
  have hK_nn : 0 ≤ B.Kbvp := B.Kbvp_pos.le
  let d : ℝ := dist u₁ u₂
  have hd_nn : 0 ≤ d := dist_nonneg
  -- Step 1: Pointwise displacement `|p₁.1 - p₂.1| + |p₁.2 - p₂.2| ≤ 2 d`.
  have hpt_dist : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(evalPathGen b₀ b₁ u₁ t).1 - (evalPathGen b₀ b₁ u₂ t).1| +
        |(evalPathGen b₀ b₁ u₁ t).2 - (evalPathGen b₀ b₁ u₂ t).2| ≤ 2 * d := by
    intro t _
    have hu_le : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) ≤ d :=
      ContinuousMap.dist_apply_le_dist (clamp01 t)
    have hu_dist : |(u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1| ≤ d ∧
        |(u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2| ≤ d := by
      have h : dist (u₁ (clamp01 t)) (u₂ (clamp01 t)) =
          max (dist (u₁ (clamp01 t)).1 (u₂ (clamp01 t)).1)
            (dist (u₁ (clamp01 t)).2 (u₂ (clamp01 t)).2) := Prod.dist_eq
      rw [Real.dist_eq, Real.dist_eq] at h
      exact ⟨le_trans (h ▸ le_max_left _ _) hu_le, le_trans (h ▸ le_max_right _ _) hu_le⟩
    have h1 : (evalPathGen b₀ b₁ u₁ t).1 - (evalPathGen b₀ b₁ u₂ t).1 =
        (u₁ (clamp01 t)).1 - (u₂ (clamp01 t)).1 := by unfold evalPathGen; ring
    have h2 : (evalPathGen b₀ b₁ u₁ t).2 - (evalPathGen b₀ b₁ u₂ t).2 =
        (u₁ (clamp01 t)).2 - (u₂ (clamp01 t)).2 := by unfold evalPathGen; ring
    rw [h1, h2]
    linarith
  -- Step 2: `|invA2IntGen u₁ - invA2IntGen u₂| ≤ 4 Amax M1 d`.
  have hI_diff : |invA2IntGen M b₀ b₁ u₁ - invA2IntGen M b₀ b₁ u₂| ≤ 4 * B.Amax * B.M1 * d := by
    have hc₁ : Continuous (fun t => 1 / (M.warp (evalPathGen b₀ b₁ u₁ t)) ^ 2) :=
      continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u₁)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')
    have hc₂ : Continuous (fun t => 1 / (M.warp (evalPathGen b₀ b₁ u₂ t)) ^ 2) :=
      continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u₂)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')
    unfold invA2IntGen
    rw [← intervalIntegral.integral_sub (hc₁.intervalIntegrable (μ := volume) 0 1)
      (hc₂.intervalIntegrable (μ := volume) 0 1)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => 1 / (M.warp (evalPathGen b₀ b₁ u₁ t)) ^ 2 -
        1 / (M.warp (evalPathGen b₀ b₁ u₂ t)) ^ 2)
      (C := 4 * B.Amax * B.M1 * d) fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        let a₁ := M.warp (evalPathGen b₀ b₁ u₁ t)
        let a₂ := M.warp (evalPathGen b₀ b₁ u₂ t)
        have ha₁ : 1 ≤ a₁ := B.hwarp_ge _
        have ha₂ : 1 ≤ a₂ := B.hwarp_ge _
        have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le _
        have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le _
        have hdiff_a : |a₁ - a₂| ≤ 2 * B.M1 * d := by
          have h1 := B.hwarp_lip (evalPathGen b₀ b₁ u₁ t) (evalPathGen b₀ b₁ u₂ t)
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
  -- Step 3: `|J₁² - J₂²| ≤ 8 Δz² Amax^7 M1 d`.
  have hJ_sq_diff : |(angMomGen M b₀ b₁ Δz u₁) ^ 2 - (angMomGen M b₀ b₁ Δz u₂) ^ 2| ≤
      8 * Δz ^ 2 * B.Amax ^ 7 * B.M1 * d := by
    obtain ⟨hI1_lo, _⟩ := invA2IntGen_bounds B b₀ b₁ u₁
    obtain ⟨hI2_lo, _⟩ := invA2IntGen_bounds B b₀ b₁ u₂
    have hI1_pos : 0 < invA2IntGen M b₀ b₁ u₁ := lt_of_lt_of_le (by positivity) hI1_lo
    have hI2_pos : 0 < invA2IntGen M b₀ b₁ u₂ := lt_of_lt_of_le (by positivity) hI2_lo
    have hJ1_hi := abs_angMomGen_le B b₀ b₁ Δz u₁
    have hJ2_hi := abs_angMomGen_le B b₀ b₁ Δz u₂
    have hJ_diff : |angMomGen M b₀ b₁ Δz u₁ - angMomGen M b₀ b₁ Δz u₂| ≤
        4 * |Δz| * B.Amax ^ 5 * B.M1 * d := by
      unfold angMomGen
      have hrew : Δz / invA2IntGen M b₀ b₁ u₁ - Δz / invA2IntGen M b₀ b₁ u₂ =
          Δz * (invA2IntGen M b₀ b₁ u₂ - invA2IntGen M b₀ b₁ u₁) /
            (invA2IntGen M b₀ b₁ u₁ * invA2IntGen M b₀ b₁ u₂) := by
        field_simp [hI1_pos.ne', hI2_pos.ne']
      rw [hrew, abs_div, abs_mul, abs_sub_comm, abs_of_pos (mul_pos hI1_pos hI2_pos)]
      have hden_ge : 1 / B.Amax ^ 4 ≤ invA2IntGen M b₀ b₁ u₁ * invA2IntGen M b₀ b₁ u₂ := by
        have hm := mul_le_mul hI1_lo hI2_lo (by positivity) hI1_pos.le
        have h4 : (1 / B.Amax ^ 2) * (1 / B.Amax ^ 2) = 1 / B.Amax ^ 4 := by
          field_simp [hA.ne'] <;> ring
        linarith
      calc |Δz| * |invA2IntGen M b₀ b₁ u₁ - invA2IntGen M b₀ b₁ u₂| /
            (invA2IntGen M b₀ b₁ u₁ * invA2IntGen M b₀ b₁ u₂)
          ≤ |Δz| * (4 * B.Amax * B.M1 * d) / (1 / B.Amax ^ 4) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hI_diff (abs_nonneg Δz))
              (by positivity) hden_ge
        _ = 4 * |Δz| * B.Amax ^ 5 * B.M1 * d := by field_simp [hA.ne'] <;> ring
    have hJ_sum : |angMomGen M b₀ b₁ Δz u₁ + angMomGen M b₀ b₁ Δz u₂| ≤ 2 * |Δz| * B.Amax ^ 2 := by
      have htri := abs_add_le (angMomGen M b₀ b₁ Δz u₁) (angMomGen M b₀ b₁ Δz u₂)
      linarith
    have hfac : (angMomGen M b₀ b₁ Δz u₁) ^ 2 - (angMomGen M b₀ b₁ Δz u₂) ^ 2 =
        (angMomGen M b₀ b₁ Δz u₁ - angMomGen M b₀ b₁ Δz u₂) *
          (angMomGen M b₀ b₁ Δz u₁ + angMomGen M b₀ b₁ Δz u₂) := by ring
    rw [hfac, abs_mul]
    have hmul := mul_le_mul hJ_diff hJ_sum (abs_nonneg _) (by positivity)
    have hsq : |Δz| * |Δz| = Δz ^ 2 := by rw [← sq, sq_abs]
    have hrew : (4 * |Δz| * B.Amax ^ 5 * B.M1 * d) * (2 * |Δz| * B.Amax ^ 2) =
        8 * (|Δz| * |Δz|) * B.Amax ^ 7 * B.M1 * d := by ring
    rw [hrew, hsq] at hmul
    linarith
  -- Step 4: Pointwise bound on `bvpAccelGen M b₀ b₁ Δz u₁ t - bvpAccelGen M b₀ b₁ Δz u₂ t`.
  have haccel_diff : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(bvpAccelGen M b₀ b₁ Δz u₁ t).1 - (bvpAccelGen M b₀ b₁ Δz u₂ t).1| ≤ 8 * Δz ^ 2 * B.Kbvp * d ∧
      |(bvpAccelGen M b₀ b₁ Δz u₁ t).2 - (bvpAccelGen M b₀ b₁ Δz u₂ t).2| ≤ 8 * Δz ^ 2 * B.Kbvp * d := by
    intro t ht
    let p₁ := evalPathGen b₀ b₁ u₁ t
    let p₂ := evalPathGen b₀ b₁ u₂ t
    let a₁ := M.warp p₁
    let a₂ := M.warp p₂
    let J₁ := angMomGen M b₀ b₁ Δz u₁
    let J₂ := angMomGen M b₀ b₁ Δz u₂
    have ha₁ : 1 ≤ a₁ := B.hwarp_ge p₁
    have ha₂ : 1 ≤ a₂ := B.hwarp_ge p₂
    have ha₁_le : a₁ ≤ B.Amax := B.hwarp_le p₁
    have ha₂_le : a₂ ≤ B.Amax := B.hwarp_le p₂
    have hJ₂_le : J₂ ^ 2 ≤ Δz ^ 2 * B.Amax ^ 4 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg J₂) (abs_angMomGen_le B b₀ b₁ Δz u₂) 2
      rw [sq_abs] at hsq
      calc J₂ ^ 2 ≤ (|Δz| * B.Amax ^ 2) ^ 2 := hsq
        _ = |Δz| ^ 2 * B.Amax ^ 4 := by ring
        _ = Δz ^ 2 * B.Amax ^ 4 := by rw [sq_abs]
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
    have hcoord : ∀ (g₁ g₂ : ℝ), |g₁| ≤ B.M1 → |g₂| ≤ B.M1 → |g₁ - g₂| ≤ 2 * B.M2 * d →
        |J₁ ^ 2 * g₁ / a₁ ^ 3 - J₂ ^ 2 * g₂ / a₂ ^ 3| ≤ 8 * Δz ^ 2 * B.Kbvp * d := by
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
      have hT1 : |(J₁ ^ 2 - J₂ ^ 2) * (g₁ / a₁ ^ 3)| ≤ 8 * Δz ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
        rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
        have hga : |g₁| / a₁ ^ 3 ≤ B.M1 := le_trans (div_le_self (abs_nonneg _) ha1_3) hg₁
        have hm := mul_le_mul hJ_sq_diff hga (by positivity) (by positivity)
        linarith
      have hT2 : |J₂ ^ 2 * ((g₁ - g₂) / a₁ ^ 3)| ≤ 2 * Δz ^ 2 * B.Amax ^ 4 * B.M2 * d := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_div, abs_of_pos (by linarith : 0 < a₁ ^ 3)]
        have hga : |g₁ - g₂| / a₁ ^ 3 ≤ 2 * B.M2 * d :=
          le_trans (div_le_self (abs_nonneg _) ha1_3) hgdiff
        have hm := mul_le_mul hJ₂_le hga (by positivity) (by positivity)
        linarith
      have hT3 : |J₂ ^ 2 * g₂ * (1 / a₁ ^ 3 - 1 / a₂ ^ 3)| ≤ 6 * Δz ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have h1 : J₂ ^ 2 * |g₂| ≤ Δz ^ 2 * B.Amax ^ 4 * B.M1 :=
          mul_le_mul hJ₂_le hg₂ (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 ha3_diff (abs_nonneg _) (by positivity)
        linarith
      have hA6_le : B.Amax ^ 6 ≤ B.Amax ^ 7 := by
        have h1 : (1 : ℝ) ≤ B.Amax := B.hA_ge
        have h6 : 0 ≤ B.Amax ^ 6 := by positivity
        nlinarith [pow_succ B.Amax 6]
      have hsum_le : 8 * Δz ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d +
          2 * Δz ^ 2 * B.Amax ^ 4 * B.M2 * d +
          6 * Δz ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d ≤ 8 * Δz ^ 2 * B.Kbvp * d := by
        unfold MetricBounds.Kbvp
        have h1 : 6 * Δz ^ 2 * B.Amax ^ 6 * B.M1 ^ 2 * d ≤
            6 * Δz ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by
          have : 0 ≤ 6 * Δz ^ 2 * B.M1 ^ 2 * d := by positivity
          nlinarith
        have h2 : 0 ≤ Δz ^ 2 * B.Amax ^ 7 * B.M1 ^ 2 * d := by positivity
        have h3 : 0 ≤ Δz ^ 2 * B.Amax ^ 4 * B.M2 * d := by positivity
        linarith
      linarith
    have hg_lip := B.hgrad_lip p₁ p₂
    have hpt := hpt_dist t ht
    exact ⟨hcoord _ _ (B.hgrad_le p₁).1 (B.hgrad_le p₂).1 (by nlinarith [B.hM2_pos]),
           hcoord _ _ (B.hgrad_le p₁).2 (B.hgrad_le p₂).2 (by nlinarith [B.hM2_pos])⟩
  -- Step 5: Apply `abs_greenScalar_le` to the difference `bvpAccelGen ... u₁ - bvpAccelGen ... u₂`.
  rw [ContinuousMap.dist_le (by positivity)]
  intro ⟨s, hs⟩
  change dist (greenOp (bvpAccelGen M b₀ b₁ Δz u₁) s) (greenOp (bvpAccelGen M b₀ b₁ Δz u₂) s) ≤ _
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
  have hc1 := continuous_bvpAccelGen M b₀ b₁ Δz u₁
  have hc2 := continuous_bvpAccelGen M b₀ b₁ Δz u₂
  have hbound1 : |greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).1) s -
      greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₂ t).1) s| ≤ Δz ^ 2 * B.Kbvp * d := by
    rw [hsub_green (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).1)
      (fun t => (bvpAccelGen M b₀ b₁ Δz u₂ t).1)
      (continuous_fst.comp hc1) (continuous_fst.comp hc2)]
    have hle : |greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).1 -
        (bvpAccelGen M b₀ b₁ Δz u₂ t).1) s| ≤ (1 / 8 : ℝ) * (8 * Δz ^ 2 * B.Kbvp * d) :=
      abs_greenScalar_le ((continuous_fst.comp hc1).sub (continuous_fst.comp hc2))
        (by positivity : 0 ≤ 8 * Δz ^ 2 * B.Kbvp * d) (fun t ht => (haccel_diff t ht).1) hs
    linarith
  have hbound2 : |greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).2) s -
      greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₂ t).2) s| ≤ Δz ^ 2 * B.Kbvp * d := by
    rw [hsub_green (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).2)
      (fun t => (bvpAccelGen M b₀ b₁ Δz u₂ t).2)
      (continuous_snd.comp hc1) (continuous_snd.comp hc2)]
    have hle : |greenScalar (fun t => (bvpAccelGen M b₀ b₁ Δz u₁ t).2 -
        (bvpAccelGen M b₀ b₁ Δz u₂ t).2) s| ≤ (1 / 8 : ℝ) * (8 * Δz ^ 2 * B.Kbvp * d) :=
      abs_greenScalar_le ((continuous_snd.comp hc1).sub (continuous_snd.comp hc2))
        (by positivity : 0 ≤ 8 * Δz ^ 2 * B.Kbvp * d) (fun t ht => (haccel_diff t ht).2) hs
    linarith
  exact max_le hbound1 hbound2

lemma bvpOpGen_contractingWith {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    ContractingWith (1 / 2 : ℝ≥0) (bvpOpGen M b₀ b₁ Δz) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_⟩
  calc dist (bvpOpGen M b₀ b₁ Δz u₁) (bvpOpGen M b₀ b₁ Δz u₂)
      ≤ Δz ^ 2 * B.Kbvp * dist u₁ u₂ := dist_bvpOpGen_le B b₀ b₁ Δz u₁ u₂
    _ ≤ (1 / 2 : ℝ) * dist u₁ u₂ := mul_le_mul_of_nonneg_right hsmall dist_nonneg
    _ = ((1 / 2 : ℝ≥0) : ℝ) * dist u₁ u₂ := by norm_num

/-! ## General-Endpoint Fixed-Point Geodesic `geoCurveGen` -/

/-- Unique fixed-point base displacement solving `u = bvpOpGen M b₀ b₁ Δz u`. -/
noncomputable def bvpFixedGen {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) : LoopSpace :=
  (bvpOpGen_contractingWith B b₀ b₁ hsmall).fixedPoint (bvpOpGen M b₀ b₁ Δz)

lemma bvpFixedGen_eq {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    bvpOpGen M b₀ b₁ Δz (bvpFixedGen B b₀ b₁ hsmall) = bvpFixedGen B b₀ b₁ hsmall :=
  (bvpOpGen_contractingWith B b₀ b₁ hsmall).fixedPoint_isFixedPt

/-- General-endpoint `C¹` geodesic curve from `(b₀, z₀)` to `(b₁, z₀ + Δz)`. -/
noncomputable def geoCurveGen {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) (s : ℝ) : T3Point :=
  let u := bvpFixedGen B b₀ b₁ hsmall
  let acc := bvpAccelGen M b₀ b₁ Δz u
  let g := greenOp acc s
  let Z := z₀ + ∫ t in (0 : ℝ)..s, angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2
  ((1 - s) * b₀.1 + s * b₁.1 + g.1, (1 - s) * b₀.2 + s * b₁.2 + g.2, Z)

/-- Velocity vector of `geoCurveGen` at parameter `s`. -/
noncomputable def geoCurveGenDeriv {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) (s : ℝ) : T3Point :=
  let u := bvpFixedGen B b₀ b₁ hsmall
  let acc := bvpAccelGen M b₀ b₁ Δz u
  let g' := greenOpDeriv acc s
  let Z' := angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2
  (b₁.1 - b₀.1 + g'.1, b₁.2 - b₀.2 + g'.2, Z')

lemma geoCurveGen_base_eq_evalPathGen {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ((geoCurveGen B b₀ b₁ z₀ hsmall s).1, (geoCurveGen B b₀ b₁ z₀ hsmall s).2.1) =
      evalPathGen b₀ b₁ (bvpFixedGen B b₀ b₁ hsmall) s := by
  let u := bvpFixedGen B b₀ b₁ hsmall
  have hfix : greenOp (bvpAccelGen M b₀ b₁ Δz u) s = u ⟨s, hs⟩ := by
    simpa [u, bvpOpGen] using congrArg (fun f : LoopSpace => f ⟨s, hs⟩) (bvpFixedGen_eq B b₀ b₁ hsmall)
  have hcl : clamp01 s = ⟨s, hs⟩ := Subtype.ext (clamp01_of_mem hs)
  simp only [geoCurveGen, evalPathGen, hcl]
  ext
  · exact congrArg ((1 - s) * b₀.1 + s * b₁.1 + ·) (congrArg Prod.fst hfix)
  · exact congrArg ((1 - s) * b₀.2 + s * b₁.2 + ·) (congrArg Prod.snd hfix)

lemma hasDerivAt_geoCurveGen {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) (s : ℝ) :
    HasDerivAt (geoCurveGen B b₀ b₁ z₀ hsmall) (geoCurveGenDeriv B b₀ b₁ hsmall s) s := by
  let u := bvpFixedGen B b₀ b₁ hsmall
  have hacc : Continuous (bvpAccelGen M b₀ b₁ Δz u) := continuous_bvpAccelGen M b₀ b₁ Δz u
  have hlin1 : HasDerivAt (fun r : ℝ => (1 - r) * b₀.1 + r * b₁.1) (b₁.1 - b₀.1) s :=
    ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b₀.1).add
      ((hasDerivAt_id s).mul_const b₁.1)).congr_deriv (by ring)
  have hlin2 : HasDerivAt (fun r : ℝ => (1 - r) * b₀.2 + r * b₁.2) (b₁.2 - b₀.2) s :=
    ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b₀.2).add
      ((hasDerivAt_id s).mul_const b₁.2)).congr_deriv (by ring)
  have hg1 := hlin1.add (hasDerivAt_greenScalar (continuous_fst.comp hacc) s)
  have hg2 := hlin2.add (hasDerivAt_greenScalar (continuous_snd.comp hacc) s)
  have hZc : Continuous (fun t => angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  have hZd : HasDerivAt
      (fun x => z₀ + ∫ t in (0 : ℝ)..x, angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2)
      (angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2) s :=
    (intervalIntegral.integral_hasDerivAt_right (hZc.intervalIntegrable (μ := volume) 0 s)
      (hZc.stronglyMeasurableAtFilter _ _) hZc.continuousAt).const_add z₀
  exact hg1.prodMk (hg2.prodMk hZd)

lemma geoCurveGen_isC1 {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    IsC1Curve (geoCurveGen B b₀ b₁ z₀ hsmall) := by
  have hd : deriv (geoCurveGen B b₀ b₁ z₀ hsmall) = geoCurveGenDeriv B b₀ b₁ hsmall :=
    funext fun s => (hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv
  refine ⟨fun s _ => hd ▸ hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s, ?_⟩
  rw [hd]
  let u := bvpFixedGen B b₀ b₁ hsmall
  have hacc : Continuous (bvpAccelGen M b₀ b₁ Δz u) := continuous_bvpAccelGen M b₀ b₁ Δz u
  have hc1 : Continuous (fun s => b₁.1 - b₀.1 + (greenOpDeriv (bvpAccelGen M b₀ b₁ Δz u) s).1) :=
    continuous_const.add (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc) s).continuousAt)
  have hc2 : Continuous (fun s => b₁.2 - b₀.2 + (greenOpDeriv (bvpAccelGen M b₀ b₁ Δz u) s).2) :=
    continuous_const.add (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc) s).continuousAt)
  have hc3 : Continuous (fun s => angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2) :=
    continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u)).pow 2)
      (fun t => pow_ne_zero 2 (M.pos _).ne')
  exact (hc1.prodMk (hc2.prodMk hc3)).continuousOn

lemma geoCurveGen_endpoints {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    geoCurveGen B b₀ b₁ z₀ hsmall 0 = (b₀.1, b₀.2, z₀) ∧
      geoCurveGen B b₀ b₁ z₀ hsmall 1 = (b₁.1, b₁.2, z₀ + Δz) := by
  let u := bvpFixedGen B b₀ b₁ hsmall
  constructor
  · simp [geoCurveGen, greenOp_zero]
  · have hZ1 : ∫ t in (0 : ℝ)..1,
        angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2 = Δz := by
      have hfactor : (fun t : ℝ => angMomGen M b₀ b₁ Δz u / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2) =
          fun t => angMomGen M b₀ b₁ Δz u * (1 / (M.warp (evalPathGen b₀ b₁ u t)) ^ 2) := by
        funext t; ring
      rw [hfactor, intervalIntegral.integral_const_mul]
      change angMomGen M b₀ b₁ Δz u * invA2IntGen M b₀ b₁ u = Δz
      have hIpos : 0 < invA2IntGen M b₀ b₁ u :=
        lt_of_lt_of_le (by have := B.hA_ge; positivity) (invA2IntGen_bounds B b₀ b₁ u).1
      exact div_mul_cancel₀ Δz hIpos.ne'
    simp only [geoCurveGen, greenOp_one, sub_self, zero_mul, one_mul, zero_add, add_zero]
    congr 1
    congr 1
    exact congrArg (z₀ + ·) hZ1

/-- Exact speed-constancy along `geoCurveGen` on `[0, 1]`. -/
lemma geoCurveGen_const_speed {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    IsConstSpeed M (geoCurveGen B b₀ b₁ z₀ hsmall)
      (curveLength M (geoCurveGen B b₀ b₁ z₀ hsmall)) := by
  let γ := geoCurveGen B b₀ b₁ z₀ hsmall
  let u := bvpFixedGen B b₀ b₁ hsmall
  let acc := bvpAccelGen M b₀ b₁ Δz u
  let J := angMomGen M b₀ b₁ Δz u
  have hacc : Continuous acc := continuous_bvpAccelGen M b₀ b₁ Δz u
  let Bpath : ℝ → BasePoint := fun s => ((γ s).1, (γ s).2.1)
  let B' : ℝ → BasePoint := fun s => (b₁.1 - b₀.1 + (greenOpDeriv acc s).1,
    b₁.2 - b₀.2 + (greenOpDeriv acc s).2)
  let Efn : ℝ → ℝ := fun s => (B' s).1 ^ 2 + (B' s).2 ^ 2 + J ^ 2 / (M.warp (Bpath s)) ^ 2
  have hE_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, gNormSq M (γ s) (deriv γ s) = Efn s := by
    intro s hs
    have hd : deriv γ s = geoCurveGenDeriv B b₀ b₁ hsmall s :=
      (hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv
    have hbp : Bpath s = evalPathGen b₀ b₁ u s :=
      geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs
    rw [hd, gNormSq]
    change (B' s).1 ^ 2 + (B' s).2 ^ 2 +
        (M.warp (Bpath s)) ^ 2 * (J / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2) ^ 2 =
      (B' s).1 ^ 2 + (B' s).2 ^ 2 + J ^ 2 / (M.warp (Bpath s)) ^ 2
    rw [hbp]
    have hane : M.warp (evalPathGen b₀ b₁ u s) ≠ 0 := (M.pos _).ne'
    field_simp [hane]
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Efn 0 s := by
    intro s hs
    have hbp : Bpath s = evalPathGen b₀ b₁ u s :=
      geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs
    have hd1 : HasDerivAt (fun t => (B' t).1) (acc s).1 s :=
      (hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc) s).const_add (b₁.1 - b₀.1)
    have hd2 : HasDerivAt (fun t => (B' t).2) (acc s).2 s :=
      (hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc) s).const_add (b₁.2 - b₀.2)
    have hdB : HasDerivAt Bpath (B' s) s := by
      have hlin1 : HasDerivAt (fun r : ℝ => (1 - r) * b₀.1 + r * b₁.1) (b₁.1 - b₀.1) s :=
        ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b₀.1).add
          ((hasDerivAt_id s).mul_const b₁.1)).congr_deriv (by ring)
      have hlin2 : HasDerivAt (fun r : ℝ => (1 - r) * b₀.2 + r * b₁.2) (b₁.2 - b₀.2) s :=
        ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).mul_const b₀.2).add
          ((hasDerivAt_id s).mul_const b₁.2)).congr_deriv (by ring)
      exact (hlin1.add (hasDerivAt_greenScalar (continuous_fst.comp hacc) s)).prodMk
        (hlin2.add (hasDerivAt_greenScalar (continuous_snd.comp hacc) s))
    have hchain : HasDerivAt (fun t => M.warp (Bpath t))
        ((baseGrad M.warp (Bpath s)).1 * (B' s).1 + (baseGrad M.warp (Bpath s)).2 * (B' s).2) s :=
      hasDerivAt_warp_comp_gen M hdB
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
      simp only [acc, bvpAccelGen, ← hbp, J]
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

lemma curveLength_geoCurveGen_sq {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ} (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2) :
    (curveLength M (geoCurveGen B b₀ b₁ z₀ hsmall)) ^ 2 =
      curveEnergy M (geoCurveGen B b₀ b₁ z₀ hsmall) := by
  let γ := geoCurveGen B b₀ b₁ z₀ hsmall
  have hcs := geoCurveGen_const_speed B b₀ b₁ z₀ hsmall
  unfold curveEnergy
  have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1, gNormSq M (γ s) (deriv γ s) = (curveLength M γ) ^ 2 := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs' := hcs s hs
    unfold gNorm at hs'
    have hnn : 0 ≤ gNormSq M (γ s) (deriv γ s) := by unfold gNormSq; positivity
    rw [← hs', Real.sq_sqrt hnn]
  change (curveLength M γ) ^ 2 = ∫ s in (0 : ℝ)..1, gNormSq M (γ s) (deriv γ s)
  rw [intervalIntegral.integral_congr hcongr]
  simp

set_option maxHeartbeats 800000 in
/-- Same-lift energy lower bound for `geoCurveGen` with a quadratic penalty
on the difference of the base velocities, for arbitrary base endpoints and signed `Δz`
satisfying `hsmall` and `hconv`. -/
lemma curveEnergy_ge_geoCurveGen {M : WarpedMetric} (B : MetricBounds M)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ}
    (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : Δz ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    {η : ℝ → T3Point}
    (hη : IsC1Curve η) (hη0 : η 0 = (b₀.1, b₀.2, z₀)) (hη1 : η 1 = (b₁.1, b₁.2, z₀ + Δz)) :
    let γ := geoCurveGen B b₀ b₁ z₀ hsmall
    curveEnergy M γ +
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        (((deriv η s).1 - (deriv γ s).1) ^ 2 + ((deriv η s).2.1 - (deriv γ s).2.1) ^ 2) ≤
      curveEnergy M η := by
  intro γ
  let u := bvpFixedGen B b₀ b₁ hsmall
  let acc := bvpAccelGen M b₀ b₁ Δz u
  let J := angMomGen M b₀ b₁ Δz u
  have hγ_C1 := geoCurveGen_isC1 B b₀ b₁ z₀ hsmall
  have hγ_end := geoCurveGen_endpoints B b₀ b₁ z₀ hsmall
  have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hη.1 s hs).continuousAt.continuousWithinAt
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hγ_C1.1 s hs).continuousAt.continuousWithinAt
  let Bη : ℝ → BasePoint := fun s => ((η s).1, (η s).2.1)
  let Bγ : ℝ → BasePoint := fun s => ((γ s).1, (γ s).2.1)
  let g₁ : ℝ := ∫ s in (0 : ℝ)..1, 1 / (M.warp (Bη s)) ^ 2
  let g₀ : ℝ := invA2IntGen M b₀ b₁ u
  have hBη_cont : ContinuousOn Bη (Set.Icc (0 : ℝ) 1) :=
    (continuous_fst.continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _)).prodMk
      ((continuous_fst.comp continuous_snd).continuousOn.comp hη_cont (fun _ _ => Set.mem_univ _))
  have hinv_Bη_cont : ContinuousOn (fun s => 1 / (M.warp (Bη s)) ^ 2) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.div
      ((M.smooth.continuous.continuousOn.comp hBη_cont (fun _ _ => Set.mem_univ _)).pow 2)
      (fun _ _ => pow_ne_zero 2 (M.pos _).ne')
  have hg₁_lo : 1 / B.Amax ^ 2 ≤ g₁ := by
    have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      ((continuous_const (y := 1 / B.Amax ^ 2)).intervalIntegrable (μ := volume) 0 1)
      (hinv_Bη_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun _ _ =>
        one_div_le_one_div_of_le (pow_pos (M.pos _) 2) (pow_le_pow_left₀ (M.pos _).le (B.hwarp_le _) 2)
    simpa [g₁] using h
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hg₁_pos : 0 < g₁ := lt_of_lt_of_le (by positivity) hg₁_lo
  have hg₀_lo := (invA2IntGen_bounds B b₀ b₁ u).1
  have hg₀_pos : 0 < g₀ := lt_of_lt_of_le (by positivity) hg₀_lo
  have hZη_int : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = Δz := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      exact (hη.1 s hs).snd.snd
    have hc : ContinuousOn (fun s => (deriv η s).2.2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    simp [hη0, hη1]
  -- Step 1: Fiber Cauchy–Schwarz for signed `Δz`: `∫ a(Bη)² (Zη')² ≥ Δz² / g₁`.
  have hfiber_CS : Δz ^ 2 / g₁ ≤ ∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 := by
    let c := Δz / g₁
    have ha_cont : ContinuousOn (fun s => M.warp (Bη s)) (Set.Icc (0 : ℝ) 1) :=
      M.smooth.continuous.continuousOn.comp hBη_cont (fun _ _ => Set.mem_univ _)
    have hdz_cont : ContinuousOn (fun s => (deriv η s).2.2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_snd.comp continuous_snd).continuousOn.comp hη.2 (fun _ _ => Set.mem_univ _)
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
    have hexp : ∫ s in (0 : ℝ)..1, (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 =
        (∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) - Δz ^ 2 / g₁ := by
      have h1 : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          (M.warp (Bη s) * (deriv η s).2.2 - c / M.warp (Bη s)) ^ 2 =
          (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 - (2 * c) * (deriv η s).2.2 +
            c ^ 2 * (1 / (M.warp (Bη s)) ^ 2) := by
        intro s _
        have hane : M.warp (Bη s) ≠ 0 := (M.pos _).ne'
        field_simp [hane] <;> ring
      have hi1 : IntervalIntegrable (fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) volume 0 1 :=
        ((ha_cont.pow 2).mul (hdz_cont.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hi2 : IntervalIntegrable (fun s => (2 * c) * (deriv η s).2.2) volume 0 1 :=
        (continuousOn_const.mul hdz_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hi3 : IntervalIntegrable (fun s => c ^ 2 * (1 / (M.warp (Bη s)) ^ 2)) volume 0 1 :=
        (continuousOn_const.mul hinv_Bη_cont).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [intervalIntegral.integral_congr h1,
        intervalIntegral.integral_add
          (f := fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2 - (2 * c) * (deriv η s).2.2)
          (g := fun s => c ^ 2 * (1 / (M.warp (Bη s)) ^ 2)) (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub
          (f := fun s => (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2)
          (g := fun s => (2 * c) * (deriv η s).2.2) hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hZη_int]
      change (∫ s in (0 : ℝ)..1, (M.warp (Bη s)) ^ 2 * ((deriv η s).2.2) ^ 2) - 2 * c * Δz + c ^ 2 * g₁ = _
      dsimp only [c]
      field_simp [hg₁_pos.ne'] <;> ring
    linarith
  -- Step 2: Exact fiber energy of `γ` equals `Δz² / g₀`.
  have hfiber_γ : ∫ s in (0 : ℝ)..1, (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2 = Δz ^ 2 / g₀ := by
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        (M.warp (Bγ s)) ^ 2 * ((deriv γ s).2.2) ^ 2 = J ^ 2 * (1 / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd : (deriv γ s).2.2 = J / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2 := by
        rw [(hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv]
        rfl
      have hbp : Bγ s = evalPathGen b₀ b₁ u s := geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs
      rw [hd, hbp]
      have hane : M.warp (evalPathGen b₀ b₁ u s) ≠ 0 := (M.pos _).ne'
      field_simp [hane]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
    change J ^ 2 * g₀ = Δz ^ 2 / g₀
    dsimp only [J, angMomGen, g₀]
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
    have hq_deriv : ∀ t : ℝ, HasDerivAt q (q' t) t := by
      intro t
      have hp_d1 : HasDerivAt (fun r => (Bγ s).1 + r * (v s).1) (v s).1 t :=
        (((hasDerivAt_id' t).mul_const (v s).1).const_add (Bγ s).1).congr_deriv (by ring)
      have hp_d2 : HasDerivAt (fun r => (Bγ s).2 + r * (v s).2) (v s).2 t :=
        (((hasDerivAt_id' t).mul_const (v s).2).const_add (Bγ s).2).congr_deriv (by ring)
      have hchain : HasDerivAt (fun r => M.warp (p r))
          ((baseGrad M.warp (p t)).1 * (v s).1 + (baseGrad M.warp (p t)).2 * (v s).2) t :=
        hasDerivAt_warp_comp_gen M (hp_d1.prodMk hp_d2)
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
        have htri := abs_add_le ((baseGrad M.warp (p 0)).1 * (v s).1)
          ((baseGrad M.warp (p 0)).2 * (v s).2)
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
        dsimp only [q', a₁, a₀, D₁, D₀]; ring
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
        have hA2 : 2 * |D₀| * |1 / a₁ ^ 3 - 1 / a₀ ^ 3| ≤
            6 * B.M1 ^ 2 * t * (|(v s).1| + |(v s).2|) ^ 2 := by
          have h1 : |1 / a₁ ^ 3 - 1 / a₀ ^ 3| ≤ 3 * B.M1 * t * (|(v s).1| + |(v s).2|) := by
            linarith only [hinv3, hda]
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
  -- Step 4: Convexity of `r ↦ 1/r` + integration by parts + Poincaré!
  have hinv_conv : Δz ^ 2 / g₁ - Δz ^ 2 / g₀ ≥ -(J ^ 2) * (g₁ - g₀) := by
    have hrew : Δz ^ 2 / g₁ - Δz ^ 2 / g₀ - (-(J ^ 2) * (g₁ - g₀)) =
        Δz ^ 2 * (g₁ - g₀) ^ 2 / (g₀ ^ 2 * g₁) := by
      dsimp only [J, angMomGen, g₀]
      have hi_ne : invA2IntGen M b₀ b₁ u ≠ 0 := hg₀_pos.ne'
      field_simp [hi_ne, hg₁_pos.ne'] <;> ring
    have hnn : 0 ≤ Δz ^ 2 * (g₁ - g₀) ^ 2 / (g₀ ^ 2 * g₁) := by positivity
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
  have hibp : ∫ s in (0 : ℝ)..1, ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) =
      -(∫ s in (0 : ℝ)..1, ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) := by
    have hacc_c : Continuous acc := continuous_bvpAccelGen M b₀ b₁ Δz u
    let prodFn : ℝ → ℝ := fun s =>
      (b₁.1 - b₀.1 + (greenOpDeriv acc s).1) * (v s).1 +
      (b₁.2 - b₀.2 + (greenOpDeriv acc s).2) * (v s).2
    have hderiv_p : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt prodFn
          (((acc s).1 * (v s).1 + (acc s).2 * (v s).2) +
           ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2)) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hd1 := ((hasDerivAt_greenScalarDeriv (continuous_fst.comp hacc_c) s).const_add
        (b₁.1 - b₀.1)).mul (hv_deriv1 s hs)
      have hd2 := ((hasDerivAt_greenScalarDeriv (continuous_snd.comp hacc_c) s).const_add
        (b₁.2 - b₀.2)).mul (hv_deriv2 s hs)
      have hdg := (hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv
      have hsum : HasDerivAt prodFn _ s := hd1.add hd2
      exact hsum.congr_deriv (by
        rw [hdg]
        dsimp only [geoCurveGenDeriv, greenOpDeriv, acc, u, Function.comp_apply]
        simp only [Function.comp_def]
        ring)
    have hint1 : IntervalIntegrable (fun s => (acc s).1 * (v s).1 + (acc s).2 * (v s).2) volume 0 1 :=
      (((continuous_fst.comp hacc_c).continuousOn.mul
          (continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))).add
        ((continuous_snd.comp hacc_c).continuousOn.mul
          (continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hint2 : IntervalIntegrable (fun s => (deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) volume 0 1 :=
      (((continuous_fst.continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
          (continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _))).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).mul
          (continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)))).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_p (hint1.add hint2)
    have hp0 : prodFn 0 = 0 := by simp [prodFn, hv0]
    have hp1 : prodFn 1 = 0 := by simp [prodFn, hv1]
    rw [hp0, hp1, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
    linarith
  have hg_diff_bound : J ^ 2 * (g₁ - g₀) ≤
      -2 * (∫ s in (0 : ℝ)..1, ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) +
      J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) * ∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2) := by
    have hinv_Bγ_cont : ContinuousOn (fun s => 1 / (M.warp (evalPathGen b₀ b₁ u s)) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      (continuous_const.div ((M.smooth.continuous.comp (continuous_evalPathGen b₀ b₁ u)).pow 2)
        (fun t => pow_ne_zero 2 (M.pos _).ne')).continuousOn
    have hdiff_eq : g₁ - g₀ = ∫ s in (0 : ℝ)..1, (1 / (M.warp (Bη s)) ^ 2 - 1 / (M.warp (Bγ s)) ^ 2) := by
      have hg0_eq : g₀ = ∫ s in (0 : ℝ)..1, 1 / (M.warp (Bγ s)) ^ 2 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        dsimp only [Bγ, γ, u]
        rw [geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs]
      rw [hg0_eq, ← intervalIntegral.integral_sub (hinv_Bη_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((hinv_Bγ_cont.congr fun s hs => by
          dsimp only [Bγ, γ, u]
          rw [geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs]).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one)]
    have hBγ_cont : ContinuousOn Bγ (Set.Icc (0 : ℝ) 1) :=
      (continuous_fst.continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)).prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _))
    have hrhs_cont : ContinuousOn (fun s =>
        -(2 / (M.warp (Bγ s)) ^ 3) *
          ((baseGrad M.warp (Bγ s)).1 * (v s).1 + (baseGrad M.warp (Bγ s)).2 * (v s).2) +
        (12 * B.M1 ^ 2 + 4 * B.M2) / 2 * ((v s).1 ^ 2 + (v s).2 ^ 2)) (Set.Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun s => -(2 / (M.warp (Bγ s)) ^ 3)) (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_const.div ((M.smooth.continuous.continuousOn.comp hBγ_cont (fun _ _ => Set.mem_univ _)).pow 3)
          (fun _ _ => pow_ne_zero 3 (M.pos _).ne')).neg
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
    have hint_le := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      ((hinv_Bη_cont.sub (hinv_Bγ_cont.congr fun s hs => by
        dsimp only [Bγ, γ, u]
        rw [geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs])).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one)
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
        have hbp := geoCurveGen_base_eq_evalPathGen B b₀ b₁ z₀ hsmall hs
        dsimp only [acc, bvpAccelGen, J]
        rw [← hbp]
        ring
      have hacc_c : Continuous acc := continuous_bvpAccelGen M b₀ b₁ Δz u
      have hi1 : IntervalIntegrable (fun s => (-2) * ((acc s).1 * (v s).1 + (acc s).2 * (v s).2)) volume 0 1 :=
        (continuousOn_const.mul
          (((continuous_fst.comp hacc_c).continuousOn.mul
              (continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))).add
           ((continuous_snd.comp hacc_c).continuousOn.mul
              (continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _))))).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one
      have hi2 : IntervalIntegrable (fun s => (J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2)) *
          ((v s).1 ^ 2 + (v s).2 ^ 2)) volume 0 1 :=
        (continuousOn_const.mul
          (((continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).add
           ((continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2))).intervalIntegrable_of_Icc
          (μ := volume) zero_le_one
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hpoinc : ∫ s in (0 : ℝ)..1, ((v s).1 ^ 2 + (v s).2 ^ 2) ≤
      ∫ s in (0 : ℝ)..1, ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
    have hp1 := poincare_Icc_zero_one hv_deriv1
      (continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)) (congrArg Prod.fst hv0)
    have hp2 := poincare_Icc_zero_one hv_deriv2
      (continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)) (congrArg Prod.snd hv0)
    have hv1' : IntervalIntegrable (fun s => (v s).1 ^ 2) volume 0 1 :=
      ((continuous_fst.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hv2' : IntervalIntegrable (fun s => (v s).2 ^ 2) volume 0 1 :=
      ((continuous_snd.continuousOn.comp hv_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hdv1' : IntervalIntegrable (fun s => (v' s).1 ^ 2) volume 0 1 :=
      ((continuous_fst.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    have hdv2' : IntervalIntegrable (fun s => (v' s).2 ^ 2) volume 0 1 :=
      ((continuous_snd.continuousOn.comp hv'_cont (fun _ _ => Set.mem_univ _)).pow 2).intervalIntegrable_of_Icc
        (μ := volume) zero_le_one
    rw [intervalIntegral.integral_add (f := fun s => (v s).1 ^ 2) (g := fun s => (v s).2 ^ 2) hv1' hv2',
      intervalIntegral.integral_add (f := fun s => (v' s).1 ^ 2) (g := fun s => (v' s).2 ^ 2) hdv1' hdv2']
    linarith
  have hJ2_conv : J ^ 2 * ((12 * B.M1 ^ 2 + 4 * B.M2) / 2) ≤ 1 / 2 := by
    have hJ2 : J ^ 2 ≤ Δz ^ 2 * B.Amax ^ 4 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg J) (abs_angMomGen_le B b₀ b₁ Δz u) 2
      rw [sq_abs] at hsq
      calc J ^ 2 ≤ (|Δz| * B.Amax ^ 2) ^ 2 := hsq
        _ = |Δz| ^ 2 * B.Amax ^ 4 := by ring
        _ = Δz ^ 2 * B.Amax ^ 4 := by rw [sq_abs]
    have hK_nn : 0 ≤ (12 * B.M1 ^ 2 + 4 * B.M2) / 2 := by
      have := B.hM1_pos; have := B.hM2_pos; positivity
    have h1 := mul_le_mul_of_nonneg_right hJ2 hK_nn
    linarith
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
    rw [← intervalIntegral.integral_sub (hc_η.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_γ.intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        ((deriv η s).1 ^ 2 + (deriv η s).2.1 ^ 2) - ((deriv γ s).1 ^ 2 + (deriv γ s).2.1 ^ 2) =
        2 * ((deriv γ s).1 * (v' s).1 + (deriv γ s).2.1 * (v' s).2) + ((v' s).1 ^ 2 + (v' s).2 ^ 2) := by
      intro s _; dsimp only [v']; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hc_cross.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        (hc_v'.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const_mul]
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
    exact intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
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
    exact intervalIntegral.integral_add (hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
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

set_option maxHeartbeats 800000 in
/-- Global length minimization of `geoCurveGen` among `C¹` curves and strict uniqueness among
constant-speed minimizers from `(b₀, z₀)` to `(b₁, z₀ + Δz)` under the two smallness conditions
on `Δz` (`hsmall`, `hconv`) and a `(0, 0, 0)`-class `C¹` curve of length `< r ≤ π`. -/
lemma geoCurveGen_isUniqueShortestGeodesic {M : WarpedMetric} (B : MetricBounds M)
    {r : ℝ} (hr_pi : r ≤ Real.pi)
    (b₀ b₁ : BasePoint) (z₀ : ℝ) {Δz : ℝ}
    (hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2)
    (hconv : Δz ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1)
    {η₀ : ℝ → T3Point} (hη₀ : IsC1Curve η₀)
    (hη₀_0 : η₀ 0 = (b₀.1, b₀.2, z₀)) (hη₀_1 : η₀ 1 = (b₁.1, b₁.2, z₀ + Δz))
    (hη₀_lt : curveLength M η₀ < r) :
    IsUniqueShortestGeodesic M (b₀.1, b₀.2, z₀) (b₁.1, b₁.2, z₀ + Δz)
      (geoCurveGen B b₀ b₁ z₀ hsmall) := by
  let γ := geoCurveGen B b₀ b₁ z₀ hsmall
  have hγ_C1 := geoCurveGen_isC1 B b₀ b₁ z₀ hsmall
  have hγ_end := geoCurveGen_endpoints B b₀ b₁ z₀ hsmall
  have hγ_cs := geoCurveGen_const_speed B b₀ b₁ z₀ hsmall
  -- Step 1: Length comparison in the `(0, 0, 0)` homotopy class via `ε`-arclength reparametrization.
  have hlen_zero_class : ∀ η : ℝ → T3Point,
      IsC1Curve η → η 0 = (b₀.1, b₀.2, z₀) → η 1 = (b₁.1, b₁.2, z₀ + Δz) →
      curveLength M γ ≤ curveLength M η := by
    intro η hη hη0 hη1
    have hη_cont : ContinuousOn η (Set.Icc (0 : ℝ) 1) := fun s hs =>
      (hη.1 s hs).continuousAt.continuousWithinAt
    have hLη_nn : 0 ≤ curveLength M η :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    have hLγ_nn : 0 ≤ curveLength M γ :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let L := curveLength M η
    let w : ℝ → ℝ := fun s => gNorm M (η (clamp01 s : ℝ)) (deriv η (clamp01 s : ℝ)) + ε
    have hw_cont : Continuous w := by
      have hcl : Continuous (fun s : ℝ => (clamp01 s : ℝ)) :=
        continuous_subtype_val.comp continuous_clamp01
      have h1 : Continuous (fun s => η (clamp01 s : ℝ)) :=
        hη_cont.comp_continuous hcl fun s => (clamp01 s).2
      have h2 : Continuous (fun s => deriv η (clamp01 s : ℝ)) :=
        hη.2.comp_continuous hcl fun s => (clamp01 s).2
      have ha : Continuous (fun s => M.warp ((η (clamp01 s : ℝ)).1, (η (clamp01 s : ℝ)).2.1)) :=
        M.smooth.continuous.comp ((continuous_fst.comp h1).prodMk (continuous_fst.comp (continuous_snd.comp h1)))
      have hsq : Continuous (fun s => gNormSq M (η (clamp01 s : ℝ)) (deriv η (clamp01 s : ℝ))) :=
        (((continuous_fst.comp h2).pow 2).add ((continuous_fst.comp (continuous_snd.comp h2)).pow 2)).add
          ((ha.pow 2).mul ((continuous_snd.comp (continuous_snd.comp h2)).pow 2))
      exact (Real.continuous_sqrt.comp hsq).add continuous_const
    have hw_ge : ∀ s : ℝ, ε ≤ w s := fun s => by
      dsimp only [w, gNorm]; linarith [Real.sqrt_nonneg (gNormSq M (η (clamp01 s : ℝ)) (deriv η (clamp01 s : ℝ)))]
    have hLε_pos : 0 < L + ε := by linarith
    let τ : ℝ → ℝ := fun s => (∫ t in (0 : ℝ)..s, w t) / (L + ε)
    have hτ_deriv : ∀ s : ℝ, HasDerivAt τ (w s / (L + ε)) s := fun s =>
      (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable (μ := volume) 0 s)
        (hw_cont.stronglyMeasurableAtFilter _ _) hw_cont.continuousAt).div_const (L + ε)
    let c := ε / (L + ε)
    have hc_pos : 0 < c := div_pos hε hLε_pos
    have hmono : Monotone (fun s => τ s - c * s) :=
      monotone_of_deriv_nonneg
        (fun s => (HasDerivAt.sub (hτ_deriv s) ((hasDerivAt_id' s).const_mul c)).differentiableAt)
        fun s => by
          have hd : HasDerivAt (fun t => τ t - c * t) (w s / (L + ε) - c * 1) s :=
            HasDerivAt.sub (hτ_deriv s) ((hasDerivAt_id' s).const_mul c)
          rw [hd.deriv]
          have : c ≤ w s / (L + ε) := div_le_div_of_nonneg_right (hw_ge s) hLε_pos.le
          linarith
    have hτ_strict : StrictMono τ := fun a b hab => by
      have hm := hmono hab.le; dsimp only at hm; nlinarith
    have hτ_0 : τ 0 = 0 := by simp [τ]
    have hτ_1 : τ 1 = 1 := by
      unfold τ
      have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) 1, w t = gNorm M (η t) (deriv η t) + ε := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp [w, clamp01_of_mem ht]
      have hg_int : IntervalIntegrable (fun t => gNorm M (η t) (deriv η t)) volume 0 1 :=
        ((hw_cont.sub (continuous_const (y := ε))).continuousOn.congr fun t ht => by
          simp [w, clamp01_of_mem ht]).intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_add (f := fun t => gNorm M (η t) (deriv η t)) (g := fun _ => ε)
          hg_int (continuous_const.intervalIntegrable (μ := volume) 0 1)]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      exact div_self hLε_pos.ne'
    have hτ_surj : Function.Surjective τ := by
      intro y
      let K := |y| / c + 1
      have hK_pos : 0 < K := by positivity
      have hhi : y ≤ τ K := by
        have h1 := hmono hK_pos.le
        simp only [hτ_0, mul_zero, sub_zero] at h1
        have h2 : |y| < c * K := by dsimp only [K]; field_simp [hc_pos.ne']; linarith
        linarith [le_abs_self y]
      have hlo : τ (-K) ≤ y := by
        have h1 := hmono (by linarith : -K ≤ 0)
        simp only [hτ_0, mul_zero, sub_zero] at h1
        have h2 : |y| < c * K := by dsimp only [K]; field_simp [hc_pos.ne']; linarith
        linarith [neg_abs_le y]
      have hcont : Continuous τ := Differentiable.continuous (fun s => (hτ_deriv s).differentiableAt)
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by linarith : -K ≤ K) hcont.continuousOn ⟨hlo, hhi⟩
      exact ⟨s, hs⟩
    let iso : ℝ ≃o ℝ := hτ_strict.orderIsoOfSurjective τ hτ_surj
    let σ : ℝ → ℝ := iso.symm
    have hσ_cont : Continuous σ := iso.toHomeomorph.symm.continuous
    have hτσ : ∀ u : ℝ, τ (σ u) = u := iso.apply_symm_apply
    have hσ0 : σ 0 = 0 := by conv_lhs => rw [← hτ_0]; exact iso.symm_apply_apply 0
    have hσ1 : σ 1 = 1 := by conv_lhs => rw [← hτ_1]; exact iso.symm_apply_apply 1
    have hσ_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1, σ u ∈ Set.Icc (0 : ℝ) 1 := fun u hu =>
      ⟨hσ0 ▸ iso.symm.monotone hu.1, hσ1 ▸ iso.symm.monotone hu.2⟩
    have hσ_deriv : ∀ u : ℝ, HasDerivAt σ ((L + ε) / w (σ u)) u := by
      intro u
      have hw_pos : 0 < w (σ u) / (L + ε) := div_pos (lt_of_lt_of_le hε (hw_ge (σ u))) hLε_pos
      have hinv := (hτ_deriv (σ u)).of_local_left_inverse hσ_cont.continuousAt hw_pos.ne'
        (Filter.Eventually.of_forall hτσ)
      convert hinv using 1
      rw [inv_div]
    let ηε : ℝ → T3Point := η ∘ σ
    have hηε_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt ηε (((L + ε) / w (σ u)) • deriv η (σ u)) u := fun u hu => by
      simpa [ηε] using (hη.1 (σ u) (hσ_Icc u hu)).scomp u (hσ_deriv u)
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
          unfold gNormSq; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        change gNormSq M (η (σ u)) (((L + ε) / w (σ u)) • deriv η (σ u)) ≤ _
        rw [hscale]
        have hgn_nn : 0 ≤ gNormSq M (η (σ u)) (deriv η (σ u)) := by unfold gNormSq; positivity
        have hgn_le_w : Real.sqrt (gNormSq M (η (σ u)) (deriv η (σ u))) ≤ w (σ u) := by
          dsimp only [w, gNorm]; rw [clamp01_of_mem (hσ_Icc u hu)]; linarith
        have hsq_le : gNormSq M (η (σ u)) (deriv η (σ u)) ≤ (w (σ u)) ^ 2 := by
          rw [← Real.sq_sqrt hgn_nn]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgn_le_w 2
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
        (hsq_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
        ((continuous_const (y := (L + ε) ^ 2)).intervalIntegrable (μ := volume) 0 1) hpt
      simpa [curveEnergy] using hint
    have hE_ge := curveEnergy_ge_geoCurveGen B b₀ b₁ z₀ hsmall hconv hηε_C1
      (by simp [ηε, hσ0, hη0]) (by simp [ηε, hσ1, hη1])
    have hnn_rem : 0 ≤ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..1,
        (((deriv ηε s).1 - (deriv γ s).1) ^ 2 + ((deriv ηε s).2.1 - (deriv γ s).2.1) ^ 2) :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => by positivity)
    have hsq_le : (curveLength M γ) ^ 2 ≤ (L + ε) ^ 2 := by
      rw [curveLength_geoCurveGen_sq]; linarith
    nlinarith
  -- Step 2: `curveLength M γ < r` and coordinate bounds `< r` from `η₀`.
  have hγ_lt_r : curveLength M γ < r :=
    lt_of_le_of_lt (hlen_zero_class η₀ hη₀ hη₀_0 hη₀_1) hη₀_lt
  have hcd₀ := coord_diff_le_curveLength B hη₀
  rw [hη₀_0, hη₀_1] at hcd₀
  have hdx_lt : |b₁.1 - b₀.1| < r := lt_of_le_of_lt hcd₀.1 hη₀_lt
  have hdy_lt : |b₁.2 - b₀.2| < r := lt_of_le_of_lt hcd₀.2.1 hη₀_lt
  have hdz_lt : |Δz| < r := by
    have h := lt_of_le_of_lt hcd₀.2.2 hη₀_lt
    simpa [add_sub_cancel_left] using h
  -- Step 3: Nonzero deck shifts `k ≠ (0, 0, 0)` strictly exceed `curveLength M γ`.
  have hlen_nonzero_class : ∀ (η : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
      IsC1Curve η → η 0 = (b₀.1, b₀.2, z₀) → η 1 = t3Shift (b₁.1, b₁.2, z₀ + Δz) k →
      k ≠ (0, 0, 0) → curveLength M γ < curveLength M η := by
    intro η ⟨k1, k2, k3⟩ hη hη0 hη1 hk
    have hcd := coord_diff_le_curveLength B hη
    rw [hη0, hη1] at hcd
    have h2pi_shift : ∀ (u : ℝ) (m : ℤ), |u| < r → m ≠ 0 →
        r < |u + 2 * Real.pi * (m : ℝ)| := by
      intro u m hu hm
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
        exact_mod_cast this
      have h2pi_le : 2 * Real.pi ≤ |2 * Real.pi * (m : ℝ)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      have htri := abs_add_le (u + 2 * Real.pi * (m : ℝ)) (-u)
      simp only [add_neg_cancel_comm, abs_neg] at htri
      linarith
    by_cases hk1 : k1 ≠ 0
    · have h1 := h2pi_shift (b₁.1 - b₀.1) k1 hdx_lt hk1
      have hrew : (t3Shift (b₁.1, b₁.2, z₀ + Δz) (k1, k2, k3)).1 - b₀.1 =
          (b₁.1 - b₀.1) + 2 * Real.pi * (k1 : ℝ) := by unfold t3Shift; ring
      rw [hrew] at hcd
      linarith [hcd.1]
    · have hk1 : k1 = 0 := not_ne_iff.mp hk1
      by_cases hk2 : k2 ≠ 0
      · have h2 := h2pi_shift (b₁.2 - b₀.2) k2 hdy_lt hk2
        have hrew : (t3Shift (b₁.1, b₁.2, z₀ + Δz) (k1, k2, k3)).2.1 - b₀.2 =
            (b₁.2 - b₀.2) + 2 * Real.pi * (k2 : ℝ) := by unfold t3Shift; ring
        rw [hrew] at hcd
        linarith [hcd.2.1]
      · have hk2 : k2 = 0 := not_ne_iff.mp hk2
        have hk3 : k3 ≠ 0 := by intro h3; exact hk (by subst hk1 hk2 h3; rfl)
        have h3 := h2pi_shift Δz k3 hdz_lt hk3
        have hrew : (t3Shift (b₁.1, b₁.2, z₀ + Δz) (k1, k2, k3)).2.2 - z₀ =
            Δz + 2 * Real.pi * (k3 : ℝ) := by unfold t3Shift; ring
        rw [hrew] at hcd
        linarith [hcd.2.2]
  -- Step 4: Assemble `IsShortestGeodesic` and strict uniqueness!
  have hshort_geo : IsShortestGeodesic M (b₀.1, b₀.2, z₀) (b₁.1, b₁.2, z₀ + Δz) γ := by
    refine ⟨hγ_C1, hγ_end.1, ⟨(0, 0, 0), by simp [γ, t3Shift, hγ_end.2]⟩, hγ_cs, ?_⟩
    intro η k hη hη0 hη1
    by_cases hk : k = (0, 0, 0)
    · rw [hk] at hη1
      simp only [t3Shift, Int.cast_zero, mul_zero, add_zero] at hη1
      exact hlen_zero_class η hη hη0 hη1
    · exact (hlen_nonzero_class η k hη hη0 hη1 hk).le
  refine ⟨hshort_geo, ?_⟩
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
    have h1 : curveEnergy M η = (curveLength M η) ^ 2 := by
      unfold curveEnergy
      have hcongr : ∀ s ∈ Set.uIcc (0 : ℝ) 1, gNormSq M (η s) (deriv η s) = (curveLength M η) ^ 2 := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hnn : 0 ≤ gNormSq M (η s) (deriv η s) := by unfold gNormSq; positivity
        rw [← hη_cs s hs, gNorm, Real.sq_sqrt hnn]
      rw [intervalIntegral.integral_congr hcongr]
      simp
    rw [h1, hlen_eq, curveLength_geoCurveGen_sq]
  have hE_strict := curveEnergy_ge_geoCurveGen B b₀ b₁ z₀ hsmall hconv hη_C1 hη0 hη1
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
          ((hsq_cont.mono hsub_Icc).intervalIntegrable_of_Icc (μ := volume) hab'.le) hsub_val
        simpa [smul_eq_mul, mul_div_assoc] using h
      have hsum1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hsq_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 (le_trans hab'.le (min_le_left _ _))⟩)).intervalIntegrable_of_Icc
          (μ := volume) (le_max_left _ _))
        ((hsq_cont.mono hsub_Icc).intervalIntegrable_of_Icc (μ := volume) hab'.le)
      have hsum2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hsq_cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩)).intervalIntegrable_of_Icc
          (μ := volume) (le_trans (le_max_left _ _) hab'.le))
        ((hsq_cont.mono (fun t ht => ⟨le_trans (le_trans (le_max_left _ _) hab'.le) ht.1, ht.2⟩)).intervalIntegrable_of_Icc
          (μ := volume) (min_le_left _ _))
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
        have hd : HasDerivWithinAt (fun x => f x - g x) (df t - dg t) (Set.Icc (0 : ℝ) 1) t :=
          (HasDerivAt.sub (hf t ht) (hg t ht)).hasDerivWithinAt
        change fderivWithin ℝ (fun x => f x - g x) (Set.Icc (0 : ℝ) 1) t = 0
        rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
        simp [hdeq t ht])
      hs ⟨le_rfl, zero_le_one⟩
  have hbase_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, (η s).1 = (γ s).1 ∧ (η s).2.1 = (γ s).2.1 := by
    intro s hs
    have h1 : (η s).1 - (γ s).1 = (η 0).1 - (γ 0).1 :=
      hconst_sub (fun x => (η x).1) (fun x => (γ x).1) (fun x => (deriv η x).1) (fun x => (deriv γ x).1)
        (fun t ht => (hη_C1.1 t ht).fst) (fun t ht => (hγ_C1.1 t ht).fst)
        (fun t ht => (hbase_d_zero t ht).1) s hs
    have h2 : (η s).2.1 - (γ s).2.1 = (η 0).2.1 - (γ 0).2.1 :=
      hconst_sub (fun x => (η x).2.1) (fun x => (γ x).2.1) (fun x => (deriv η x).2.1) (fun x => (deriv γ x).2.1)
        (fun t ht => (hη_C1.1 t ht).snd.fst) (fun t ht => (hγ_C1.1 t ht).snd.fst)
        (fun t ht => (hbase_d_zero t ht).2) s hs
    simp only [γ, hη0, hγ_end.1] at h1 h2
    exact ⟨by linarith, by linarith⟩
  -- Fiber derivative equality for arbitrary signed `Δz` (`Δz = 0` or `Δz ≠ 0`).
  have hZ_d_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv η s).2.2 = (deriv γ s).2.2 := by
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
    by_cases hdz0 : Δz = 0
    · intro s hs
      have hγ0 : (deriv γ s).2.2 = 0 := by
        rw [(hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv]
        simp [geoCurveGenDeriv, angMomGen, hdz0]
      have hη0sq : ((deriv η s).2.2) ^ 2 = 0 := by rw [hsq_eq s hs, hγ0]; ring
      rw [hγ0]
      exact sq_eq_zero_iff.mp hη0sq
    · have hγZ_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv γ s).2.2 ≠ 0 := by
        intro s _
        rw [(hasDerivAt_geoCurveGen B b₀ b₁ z₀ hsmall s).deriv]
        change angMomGen M b₀ b₁ Δz (bvpFixedGen B b₀ b₁ hsmall) /
          (M.warp (evalPathGen b₀ b₁ (bvpFixedGen B b₀ b₁ hsmall) s)) ^ 2 ≠ 0
        have hIpos : 0 < invA2IntGen M b₀ b₁ (bvpFixedGen B b₀ b₁ hsmall) :=
          lt_of_lt_of_le (by have := B.hA_ge; positivity) (invA2IntGen_bounds B b₀ b₁ _).1
        exact div_ne_zero (div_ne_zero hdz0 hIpos.ne') (pow_ne_zero 2 (M.pos _).ne')
      let ρ : ℝ → ℝ := fun s => (deriv η s).2.2 / (deriv γ s).2.2
      have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) :=
        ((continuous_snd.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).div
          ((continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _))
          hγZ_ne
      have hρ_sq : ∀ s ∈ Set.Icc (0 : ℝ) 1, (ρ s) ^ 2 = 1 := by
        intro s hs
        dsimp only [ρ]
        rw [div_pow, hsq_eq s hs, div_self (pow_ne_zero 2 (hγZ_ne s hs))]
      have hρ_pm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s = 1 ∨ ρ s = -1 := fun s hs => by
        have h := hρ_sq s hs
        have h1 : (ρ s - 1) * (ρ s + 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with ha | hb
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      have hρ_const : (∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s = 1) ∨ (∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s = -1) := by
        rcases hρ_pm 0 ⟨le_rfl, zero_le_one⟩ with h0 | h0
        · left
          intro s hs
          rcases hρ_pm s hs with h1 | hm1
          · exact h1
          · exfalso
            have h0mem : (0 : ℝ) ∈ Set.Icc (ρ s) (ρ 0) := by rw [hm1, h0]; norm_num
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hs.1
              (hρ_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩) h0mem
            have hcsq := hρ_sq c ⟨hc.1, le_trans hc.2 hs.2⟩
            rw [hc0] at hcsq
            norm_num at hcsq
        · right
          intro s hs
          rcases hρ_pm s hs with h1 | hm1
          · exfalso
            have h0mem : (0 : ℝ) ∈ Set.Icc (ρ 0) (ρ s) := by rw [h0, h1]; norm_num
            obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hs.1
              (hρ_cont.mono fun t ht => ⟨ht.1, le_trans ht.2 hs.2⟩) h0mem
            have hcsq := hρ_sq c ⟨hc.1, le_trans hc.2 hs.2⟩
            rw [hc0] at hcsq
            norm_num at hcsq
          · exact hm1
      rcases hρ_const with hplus | hminus
      · intro s hs
        have h1 := hplus s hs
        dsimp only [ρ] at h1
        exact (div_eq_one_iff_eq (hγZ_ne s hs)).mp h1
      · exfalso
        have hneg : ∀ s ∈ Set.Icc (0 : ℝ) 1, (deriv η s).2.2 = -(deriv γ s).2.2 := by
          intro s hs
          have h1 := hminus s hs
          dsimp only [ρ] at h1
          have hmul := (div_eq_iff (hγZ_ne s hs)).mp h1
          linarith
        have hZη : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = Δz := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (η t).2.2) (deriv η s).2.2 s := fun s hs =>
            (hη_C1.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuous_snd.comp continuous_snd).continuousOn.comp hη_C1.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)]
          simp [hη0, hη1]
        have hZγ : ∫ s in (0 : ℝ)..1, (deriv γ s).2.2 = Δz := by
          have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2.2) (deriv γ s).2.2 s := fun s hs =>
            (hγ_C1.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.snd
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (((continuous_snd.comp continuous_snd).continuousOn.comp hγ_C1.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)]
          simp [γ, hγ_end.1, hγ_end.2]
        have hneg_int : ∫ s in (0 : ℝ)..1, (deriv η s).2.2 = -(∫ s in (0 : ℝ)..1, (deriv γ s).2.2) := by
          rw [← intervalIntegral.integral_neg]
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le zero_le_one] at hs
          exact hneg s hs
        exact hdz0 (by linarith)
  intro s hs
  have h3 : (η s).2.2 - (γ s).2.2 = (η 0).2.2 - (γ 0).2.2 :=
    hconst_sub (fun x => (η x).2.2) (fun x => (γ x).2.2) (fun x => (deriv η x).2.2) (fun x => (deriv γ x).2.2)
      (fun t ht => (hη_C1.1 t ht).snd.snd) (fun t ht => (hγ_C1.1 t ht).snd.snd) hZ_d_eq s hs
  simp only [γ, hη0, hγ_end.1] at h3
  ext
  · exact (hbase_eq s hs).1
  · exact (hbase_eq s hs).2
  · linarith

/-! ## Positive Shortest-Geodesic Uniqueness Radius `exists_hasInjRadius` -/

/-- Every smooth warped metric `M` on `T³` satisfying `MetricBounds M` admits a positive
shortest-geodesic uniqueness radius (`HasInjRadius M r`; see the docstring of
`HasInjRadius`). -/
theorem exists_hasInjRadius {M : WarpedMetric} (B : MetricBounds M) :
    ∃ r : ℝ, HasInjRadius M r := by
  let K₂ : ℝ := B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2)
  let D : ℝ := max (2 * B.Kbvp) K₂ + 1
  have hA : 0 < B.Amax := lt_of_lt_of_le zero_lt_one B.hA_ge
  have hK₂_pos : 0 < K₂ := by
    have := B.hM1_pos; have := B.hM2_pos; dsimp only [K₂]; positivity
  have hD_gt1 : 1 < D := by
    have hpos : 0 < max (2 * B.Kbvp) K₂ := lt_of_lt_of_le hK₂_pos (le_max_right _ _)
    dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  let r : ℝ := min Real.pi (1 / D)
  have hr_pos : 0 < r := lt_min Real.pi_pos (one_div_pos.mpr hD_pos)
  have hr_pi : r ≤ Real.pi := min_le_left _ _
  have hr_D : r ≤ 1 / D := min_le_right _ _
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_D ((div_lt_one hD_pos).mpr hD_gt1)
  have hr_sq_le : r ^ 2 ≤ 1 / D := by nlinarith
  refine ⟨r, hr_pos, fun p q hlt => ?_⟩
  -- Extract a `C¹` curve `η₀` from `p` to some deck shift `t3Shift q k₀` with length `< r`.
  let S : Set ℝ := {L : ℝ | ∃ (η : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
    IsC1Curve η ∧ η 0 = p ∧ η 1 = t3Shift q k ∧ L = curveLength M η}
  have hS_ne : S.Nonempty := by
    let v : T3Point := (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2)
    let η : ℝ → T3Point := fun s => (p.1 + s * v.1, p.2.1 + s * v.2.1, p.2.2 + s * v.2.2)
    have hη_d : ∀ s : ℝ, HasDerivAt η v s := fun s =>
      let h1 : HasDerivAt (fun x => p.1 + x * v.1) v.1 s :=
        (((hasDerivAt_id' s).mul_const v.1).const_add p.1).congr_deriv (by ring)
      let h2 : HasDerivAt (fun x => p.2.1 + x * v.2.1) v.2.1 s :=
        (((hasDerivAt_id' s).mul_const v.2.1).const_add p.2.1).congr_deriv (by ring)
      let h3 : HasDerivAt (fun x => p.2.2 + x * v.2.2) v.2.2 s :=
        (((hasDerivAt_id' s).mul_const v.2.2).const_add p.2.2).congr_deriv (by ring)
      h1.prodMk (h2.prodMk h3)
    have hη_deriv : deriv η = fun _ => v := funext fun s => (hη_d s).deriv
    exact ⟨curveLength M η, η, (0, 0, 0),
      ⟨fun s _ => hη_deriv ▸ hη_d s, hη_deriv ▸ continuousOn_const⟩,
      by simp [η], by simp [η, v, t3Shift], rfl⟩
  have hex : ∃ L ∈ S, L < r := by
    by_contra h
    push Not at h
    exact not_le_of_gt hlt (le_csInf hS_ne h)
  obtain ⟨_, ⟨η₀, k₀, hη₀_C1, hη₀_0, hη₀_1, rfl⟩, hη₀_lt⟩ := hex
  let q' : T3Point := t3Shift q k₀
  let b₀ : BasePoint := (p.1, p.2.1)
  let b₁ : BasePoint := (q'.1, q'.2.1)
  let z₀ : ℝ := p.2.2
  let Δz : ℝ := q'.2.2 - p.2.2
  have hdz_lt : |Δz| < r := by
    have hcd := (coord_diff_le_curveLength B hη₀_C1).2.2
    rw [hη₀_0, hη₀_1] at hcd
    exact lt_of_le_of_lt hcd hη₀_lt
  have hdz_sq : Δz ^ 2 ≤ 1 / D := by
    have h1 : Δz ^ 2 ≤ r ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg Δz) hdz_lt.le 2
      rwa [sq_abs] at hsq
    exact le_trans h1 hr_sq_le
  have hsmall : Δz ^ 2 * B.Kbvp ≤ 1 / 2 := by
    have h2K : 2 * B.Kbvp ≤ D := by
      have h1 : 2 * B.Kbvp ≤ max (2 * B.Kbvp) K₂ := le_max_left _ _
      dsimp only [D]; linarith
    have h1 : Δz ^ 2 * B.Kbvp ≤ (1 / D) * B.Kbvp :=
      mul_le_mul_of_nonneg_right hdz_sq B.Kbvp_pos.le
    have h2 : (1 / D) * B.Kbvp ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hD_pos]
      linarith
    exact le_trans h1 h2
  have hconv : Δz ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1 := by
    have hK2_le : K₂ ≤ D := by
      have h1 : K₂ ≤ max (2 * B.Kbvp) K₂ := le_max_right _ _
      dsimp only [D]; linarith
    have h1 : Δz ^ 2 * K₂ ≤ (1 / D) * K₂ :=
      mul_le_mul_of_nonneg_right hdz_sq hK₂_pos.le
    have h2 : (1 / D) * K₂ ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one hD_pos]
      exact hK2_le
    have hrew : Δz ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) = Δz ^ 2 * K₂ := by
      dsimp only [K₂]; ring
    linarith
  have hη₀_0' : η₀ 0 = (b₀.1, b₀.2, z₀) := by rw [hη₀_0]
  have hη₀_1' : η₀ 1 = (b₁.1, b₁.2, z₀ + Δz) := by
    rw [hη₀_1]; change q' = (q'.1, q'.2.1, p.2.2 + (q'.2.2 - p.2.2)); ext <;> simp
  have huniq' : IsUniqueShortestGeodesic M p q' (geoCurveGen B b₀ b₁ z₀ hsmall) := by
    have h := geoCurveGen_isUniqueShortestGeodesic B hr_pi b₀ b₁ z₀ hsmall hconv
      hη₀_C1 hη₀_0' hη₀_1' hη₀_lt
    have hpeq : (b₀.1, b₀.2, z₀) = p := rfl
    have hqeq : (b₁.1, b₁.2, z₀ + Δz) = q' := by ext <;> simp [b₁, z₀, Δz]
    rwa [hpeq, hqeq] at h
  exact ⟨geoCurveGen B b₀ b₁ z₀ hsmall, isUniqueShortestGeodesic_t3Shift_right.mp huniq'⟩

end GekhtmanPursuit
