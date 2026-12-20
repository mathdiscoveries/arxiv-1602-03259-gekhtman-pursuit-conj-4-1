/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Specification Sanity and Non-Vacuity Tests for `GekhtmanPursuit`

Provides 3 hypothesis-satisfiability witnesses (for the 3 conditional compared theorems
parameterized by `M : WarpedMetric` with `M.warp = gekhtmanWarp`), 2 existential
conclusion-instantiation checks (for the 2 closed existential compared theorems),
concrete positive evaluations, and negative/boundary tests directly against the public
specification definitions of `GekhtmanPursuit`.
-/

@[expose] public section

namespace GekhtmanPursuit.Sanity

/-! ### Hypothesis-Satisfiability and Conclusion-Instantiation Witnesses -/

/-- Existential conclusion-instantiation check for the closed theorem `gekhtman_metric_smooth_and_ge_one`. -/
theorem gekhtman_metric_smooth_and_ge_one_nonvacuous :
    ∃ (M : WarpedMetric) (_ : M.warp = gekhtmanWarp), True := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  exact ⟨M, hM, trivial⟩

/-- Hypothesis-satisfiability witness for `unique_shortest_fiber_geodesic`. -/
theorem unique_shortest_fiber_geodesic_nonvacuous :
    ∃ (M : WarpedMetric) (_ : M.warp = gekhtmanWarp), True := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  exact ⟨M, hM, trivial⟩

/-- Hypothesis-satisfiability witness for `pursuit_velocity_asymptotic`. -/
theorem pursuit_velocity_asymptotic_nonvacuous :
    ∃ (M : WarpedMetric) (_ : M.warp = gekhtmanWarp), True := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  exact ⟨M, hM, trivial⟩

/-- Hypothesis-satisfiability witness for `cyclic_pursuit_infinite_winding`. -/
theorem cyclic_pursuit_infinite_winding_nonvacuous :
    ∃ (M : WarpedMetric) (_ : M.warp = gekhtmanWarp), True := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  exact ⟨M, hM, trivial⟩

/-- Existential conclusion-instantiation check for the closed theorem `refutation_gekhtman_conjecture_4_1`. -/
theorem refutation_gekhtman_conjecture_4_1_nonvacuous :
    ∃ (M : WarpedMetric) (N : ℕ) (_ : 3 ≤ N) (α : ℝ → T3Point)
      (_ : IsClosedGeodesic M α) (_ : IsT3Loop α), True := by
  obtain ⟨M, _, _, _, hclosed⟩ := gekhtman_metric_smooth_and_ge_one
  refine ⟨M, 3, le_rfl, fun s => (0, 0, 2 * Real.pi * s), ?_, ?_, trivial⟩
  · simpa using hclosed 0 0
  · refine ⟨(0, 0, 1), fun s => ?_⟩
    unfold t3Shift
    ext
    · simp
    · simp
    · push_cast; ring

/-! ### Affirmative Sanity Tests -/

/-- The smooth cutoff `chiCutoff` equals `1` at `0` and `0` at `1`. -/
theorem sanity_chiCutoff_values :
    chiCutoff 0 = 1 ∧ chiCutoff 1 = 0 := by
  refine ⟨chiCutoff_eq_one (by norm_num), chiCutoff_eq_zero (by norm_num)⟩

/-- Principal wrapping `wrapPi` fixes `0` and `gekhtmanWarp` equals `1` along `x = 0`. -/
theorem sanity_gekhtmanWarp_at_zero :
    wrapPi 0 = 0 ∧ gekhtmanWarp (0, 0) = 1 :=
  ⟨wrapPi_eq_self (by simp [Real.pi_pos]), gekhtmanWarp_zero_x 0⟩

/-- Every fiber closed geodesic `s ↦ (0, y₀, z₀ + 2π s)` satisfies `IsT3Loop`. -/
theorem sanity_fiber_geodesic_isT3Loop (y₀ z₀ : ℝ) :
    IsT3Loop (fun s => (0, y₀, z₀ + 2 * Real.pi * s)) := by
  refine ⟨(0, 0, 1), fun s => ?_⟩
  unfold t3Shift
  ext
  · simp
  · simp
  · push_cast; ring

/-- The Riemannian distance `t3Dist M p p` from any point to itself is `0`. -/
theorem sanity_t3Dist_self (p : T3Point) :
    ∃ M : WarpedMetric, M.warp = gekhtmanWarp ∧ t3Dist M p p = 0 := by
  obtain ⟨M, hM, hbounds, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  refine ⟨M, hM, le_antisymm ?_ ?_⟩
  · have hle := t3Dist_le_of_t3Shift (fun b => (hbounds b).2) p p (0, 0, 0)
    simp only [t3Shift, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero] at hle
    linarith
  · have h0 := distS1_nonneg p.2.1 p.2.1
    exact le_trans h0 (distS1_le_t3Dist M p p)

/-- Concrete positive-value evaluation of `gekhtmanWarp` at `(1/4, 4)`. -/
theorem sanity_gekhtmanWarp_concrete_value :
    gekhtmanWarp (1 / 4, 4) = 1 + Real.exp (-4) := by
  have h := gekhtmanWarp_eq_on_small (x := (1 / 4 : ℝ)) (y := 4) (by norm_num) (by norm_num)
  have harg : (4 : ℝ) - 1 / (1 / 4 : ℝ) = 0 := by norm_num
  have harg2 : (-1 : ℝ) / (1 / 4 : ℝ) = -4 := by norm_num
  rw [h, harg, harg2, Real.sin_zero]
  ring

/-! ### Negative / Boundary Sanity Tests -/

/-- `gekhtmanWarp` is strictly non-constant (not identically `1`). -/
theorem sanity_gekhtmanWarp_not_const_one :
    ¬ (∀ b : BasePoint, gekhtmanWarp b = 1) := by
  intro h
  have hval := sanity_gekhtmanWarp_concrete_value
  have h1 := h (1 / 4, 4)
  linarith [Real.exp_pos (-4 : ℝ)]

/-- A linear non-periodic curve `s ↦ (0, s, 0)` does not satisfy `IsT3Loop`. -/
theorem sanity_linear_not_isT3Loop :
    ¬ IsT3Loop (fun s : ℝ => ((0 : ℝ), s, (0 : ℝ))) := by
  rintro ⟨k, hper⟩
  have h0 := hper 0
  unfold t3Shift at h0
  have hy : (1 : ℝ) = 2 * Real.pi * (k.2.1 : ℝ) := by
    have := congrArg (fun p : T3Point => p.2.1) h0
    simpa using this
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rcases lt_trichotomy k.2.1 0 with hneg | hzero | hpos
  · have hk : (k.2.1 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · rw [hzero] at hy
    simp at hy
  · have hk : (1 : ℝ) ≤ (k.2.1 : ℝ) := by exact_mod_cast hpos
    nlinarith

/-- Antipodal points `(0, 0, 0)` and `(0, π, 0)` are separated by distance at least `π`. -/
theorem sanity_antipodal_y_dist_not_lt_pi :
    ∀ M : WarpedMetric, ¬ (t3Dist M (0, 0, 0) (0, Real.pi, 0) < Real.pi) := by
  intro M hlt
  have hge := distS1_le_t3Dist M (0, 0, 0) (0, Real.pi, 0)
  rw [distS1_zero_pi] at hge
  linarith

/-- A curve whose start point mismatches `p` cannot satisfy `IsShortestGeodesic M p q`. -/
theorem sanity_wrong_endpoint_not_shortest (M : WarpedMetric) :
    ¬ IsShortestGeodesic M (0, 0, 0) (0, 0, 0) (fun _ => (1, 0, 0)) := by
  intro h
  have h0 : (1 : ℝ) = 0 := congrArg Prod.fst h.2.1
  norm_num at h0

/-- The counterexample pursuit loops do not converge modulo rotations to any closed geodesic. -/
theorem sanity_refutation_excludes_all_closed_geodesics :
    ∃ (M : WarpedMetric) (N : ℕ) (hN : 3 ≤ N)
      (agent : Fin N → ℝ → T3Point) (seg : Fin N → ℝ → ℝ → T3Point),
      IsCyclicPursuit M N (by omega) agent seg ∧
      ∀ α : ℝ → T3Point, IsClosedGeodesic M α →
        ¬ ConvergesModRot M (pursuitLoop N (by omega) seg) α := by
  obtain ⟨M, N, hN, agent, seg, hpursuit, _, _, _, hno⟩ := refutation_gekhtman_conjecture_4_1
  refine ⟨M, N, hN, agent, seg, hpursuit, fun α hclosed => ?_⟩
  obtain ⟨k, _, hper⟩ := hclosed.2.1
  exact hno α ⟨k, hper⟩

/-! ### Complete Affirmative and Negative Coverage for All Challenge Definitions -/

/-- Flat Euclidean product metric (`warp ≡ 1`) on `T³`. -/
def flatMetric : WarpedMetric where
  warp := fun _ => 1
  smooth := contDiff_const
  periodic_x := fun _ _ => rfl
  periodic_y := fun _ _ => rfl
  pos := fun _ => zero_lt_one

theorem sanity_pos_t3Shift_zero :
    t3Shift ((0, 0, 0) : T3Point) (0, 0, 0) = (0, 0, 0) := by
  simp [t3Shift]

theorem sanity_neg_t3Shift_unit :
    t3Shift ((0, 0, 0) : T3Point) (1, 0, 0) ≠ (0, 0, 0) := by
  intro h
  have h1 : (0 : ℝ) + 2 * Real.pi * (1 : ℝ) = 0 := by
    simpa [t3Shift] using congrArg Prod.fst h
  linarith [Real.pi_pos]

theorem sanity_neg_warpedMetric_nonpos :
    ¬ ∃ M : WarpedMetric, M.warp ((0, 0) : BasePoint) ≤ 0 := by
  rintro ⟨M, hle⟩
  linarith [M.pos (0, 0)]

theorem sanity_pos_gNormSq_flat :
    gNormSq flatMetric (0, 0, 0) (1, 0, 0) = 1 := by
  simp [gNormSq, flatMetric]

theorem sanity_neg_gNormSq_flat :
    gNormSq flatMetric (0, 0, 0) (1, 0, 0) ≠ 0 := by
  rw [sanity_pos_gNormSq_flat]
  norm_num

theorem sanity_pos_gNorm_flat :
    gNorm flatMetric (0, 0, 0) (1, 0, 0) = 1 := by
  simp [gNorm, gNormSq, flatMetric]

theorem sanity_neg_gNorm_flat :
    gNorm flatMetric (0, 0, 0) (1, 0, 0) ≠ 0 := by
  rw [sanity_pos_gNorm_flat]
  norm_num

theorem sanity_pos_isC1Curve_const :
    IsC1Curve (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) := by
  refine ⟨fun s _ => ?_, ?_⟩
  · simpa [deriv_const] using hasDerivAt_const s (((0 : ℝ), (0 : ℝ), (0 : ℝ)))
  · have hzero : deriv (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) = fun _ => (0 : T3Point) := by
      funext s
      simp
    rw [hzero]
    exact continuousOn_const

theorem sanity_neg_isC1Curve_step :
    ¬ IsC1Curve (fun s : ℝ => (if s ≤ 0 then (0 : ℝ) else 1, (0 : ℝ), (0 : ℝ))) := by
  intro h
  have hcont : ContinuousAt (fun s : ℝ => if s ≤ 0 then (0 : ℝ) else 1) 0 :=
    continuous_fst.continuousAt.comp (h.1 0 (by norm_num)).continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  have hdist : dist (δ / 2) (0 : ℝ) < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have hval := hclose hdist
  have hnotle : ¬ (δ / 2 ≤ 0) := by linarith
  simp only [hnotle, ↓reduceIte, le_rfl, Real.dist_eq, sub_zero, abs_one] at hval
  norm_num at hval

theorem sanity_pos_curveLength_const :
    curveLength flatMetric (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) = 0 := by
  unfold curveLength
  simp [deriv_const, gNorm, gNormSq]

theorem sanity_neg_curveLength_const :
    curveLength flatMetric (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) ≠ 1 := by
  rw [sanity_pos_curveLength_const]
  norm_num

theorem sanity_pos_isConstSpeed_const :
    IsConstSpeed flatMetric (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) 0 := by
  intro s _
  simp [gNorm, gNormSq]

theorem sanity_neg_isConstSpeed_const :
    ¬ IsConstSpeed flatMetric (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) 1 := by
  intro h
  have h0 := h 0 (by norm_num)
  simp [gNorm, gNormSq] at h0

theorem sanity_pos_isShortestGeodesic_const :
    IsShortestGeodesic flatMetric (0, 0, 0) (0, 0, 0)
      (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) := by
  refine ⟨sanity_pos_isC1Curve_const, rfl, ⟨(0, 0, 0), by simp [t3Shift]⟩, ?_, ?_⟩
  · rw [sanity_pos_curveLength_const]
    exact sanity_pos_isConstSpeed_const
  · intro η _ _ _ _
    rw [sanity_pos_curveLength_const]
    unfold curveLength
    exact intervalIntegral.integral_nonneg (by norm_num) (fun s _ => Real.sqrt_nonneg _)

theorem sanity_pos_isUniqueShortestGeodesic :
    ∃ (M : WarpedMetric) (h : ℝ) (γ : ℝ → T3Point),
      IsUniqueShortestGeodesic M (0, 0, 0) (0, 0, h) γ := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  obtain ⟨N₀, _, huniq⟩ := unique_shortest_fiber_geodesic M hM
  obtain ⟨γ, hγ, _, _⟩ := huniq N₀ le_rfl (0, 0) 0
  exact ⟨M, 2 * Real.pi / (N₀ : ℝ), γ, by simpa using hγ⟩

theorem sanity_neg_isUniqueShortestGeodesic_wrong :
    ¬ IsUniqueShortestGeodesic flatMetric (0, 0, 0) (0, 0, 0) (fun _ => (1, 0, 0)) :=
  fun h => sanity_wrong_endpoint_not_shortest flatMetric h.1

theorem sanity_pos_isClosedGeodesic_fiber :
    ∃ M : WarpedMetric, IsClosedGeodesic M (fun s => (0, 0, 2 * Real.pi * s)) := by
  obtain ⟨M, _, _, _, hclosed⟩ := gekhtman_metric_smooth_and_ge_one
  exact ⟨M, by simpa using hclosed 0 0⟩

theorem sanity_neg_isClosedGeodesic_const :
    ¬ IsClosedGeodesic flatMetric (fun _ => (0, 0, 0)) := by
  intro h
  obtain ⟨k, hkne, hper⟩ := h.2.1
  have h0 := hper 0
  unfold t3Shift at h0
  have hk1 : (k.1 : ℝ) = 0 := by
    have := congrArg Prod.fst h0
    dsimp only at this
    nlinarith [Real.pi_pos]
  have hk2 : (k.2.1 : ℝ) = 0 := by
    have := congrArg (fun p : T3Point => p.2.1) h0
    dsimp only at this
    nlinarith [Real.pi_pos]
  have hk3 : (k.2.2 : ℝ) = 0 := by
    have := congrArg (fun p : T3Point => p.2.2) h0
    dsimp only at this
    nlinarith [Real.pi_pos]
  have h1 : k.1 = 0 := Int.cast_eq_zero.mp hk1
  have h2 : k.2.1 = 0 := Int.cast_eq_zero.mp hk2
  have h3 : k.2.2 = 0 := Int.cast_eq_zero.mp hk3
  apply hkne
  rcases k with ⟨a, b, c⟩
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

theorem sanity_neg_isCyclicPursuit_const :
    ¬ IsCyclicPursuit flatMetric 1 (by omega)
      (fun _ _ => (0, 0, 0)) (fun _ _ _ => (0, 0, 0)) := by
  intro h
  have hpos := h.2.2.1 ⟨0, by omega⟩ 0 le_rfl
  rw [sanity_pos_curveLength_const] at hpos
  exact lt_irrefl 0 hpos

theorem sanity_pos_hasInjRadius_gekhtman :
    ∃ (M : WarpedMetric) (r : ℝ), M.warp = gekhtmanWarp ∧ HasInjRadius M r := by
  obtain ⟨M, hM, _, _, _⟩ := gekhtman_metric_smooth_and_ge_one
  obtain ⟨B, _⟩ := exists_metricBounds_gekhtman M hM
  obtain ⟨r, hr⟩ := exists_hasInjRadius B
  exact ⟨M, r, hM, hr⟩

theorem sanity_neg_hasInjRadius_flat_gt_pi :
    ¬ HasInjRadius flatMetric (Real.pi + 1) := by
  intro h
  have hdist_le : t3Dist flatMetric (0, 0, 0) (Real.pi, 0, 0) ≤ Real.pi := by
    have hle := t3Dist_le_of_t3Shift (M := flatMetric)
      (fun _ => by change (1 : ℝ) ≤ 2; norm_num) (0, 0, 0) (Real.pi, 0, 0) (0, 0, 0)
    simp only [t3Shift, Int.cast_zero, mul_zero, add_zero, sub_zero, abs_zero,
      abs_of_pos Real.pi_pos] at hle
    linarith
  obtain ⟨γ, hγ⟩ := h.2 (0, 0, 0) (Real.pi, 0, 0) (by linarith)
  have hflatB : MetricBounds flatMetric :=
    { Amax := 1
      M1 := 1
      M2 := 1
      hA_ge := le_rfl
      hM1_pos := zero_lt_one
      hM2_pos := zero_lt_one
      hwarp_ge := fun _ => le_rfl
      hwarp_le := fun _ => le_rfl
      hgrad_le := fun _ => by simp [flatMetric, baseGrad]
      hwarp_lip := fun b₁ b₂ => by simp [flatMetric]; positivity
      hgrad_lip := fun b₁ b₂ => by simp [flatMetric, baseGrad]; positivity }
  have hlen_ge_pi : ∀ (η : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
      IsC1Curve η → η 0 = (0, 0, 0) → η 1 = t3Shift (Real.pi, 0, 0) k →
      Real.pi ≤ curveLength flatMetric η := by
    intro η k hη hη0 hη1
    have hcd := (coord_diff_le_curveLength hflatB hη).1
    rw [hη0, hη1] at hcd
    have hodd : (2 * k.1 + 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |((2 * k.1 + 1 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |2 * k.1 + 1| := Int.one_le_abs hodd
      exact_mod_cast this
    have hrew : (t3Shift (Real.pi, 0, 0) k).1 - 0 = Real.pi * ((2 * k.1 + 1 : ℤ) : ℝ) := by
      unfold t3Shift; push_cast; ring
    rw [hrew, abs_mul, abs_of_pos Real.pi_pos] at hcd
    nlinarith [Real.pi_pos]
  let η₁ : ℝ → T3Point := fun s => (Real.pi * s, 0, 0)
  let η₂ : ℝ → T3Point := fun s => (-(Real.pi * s), 0, 0)
  have hη₁_d : ∀ s : ℝ, HasDerivAt η₁ (Real.pi, 0, 0) s := fun s =>
    (((hasDerivAt_id' s).const_mul Real.pi).congr_deriv (by ring)).prodMk
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_const s (0 : ℝ)))
  have hη₂_d : ∀ s : ℝ, HasDerivAt η₂ (-Real.pi, 0, 0) s := fun s =>
    ((((hasDerivAt_id' s).const_mul Real.pi).neg).congr_deriv (by ring)).prodMk
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_const s (0 : ℝ)))
  have hη₁_deriv : deriv η₁ = fun _ => (Real.pi, 0, 0) := funext fun s => (hη₁_d s).deriv
  have hη₂_deriv : deriv η₂ = fun _ => (-Real.pi, 0, 0) := funext fun s => (hη₂_d s).deriv
  have hη₁_len : curveLength flatMetric η₁ = Real.pi := by
    unfold curveLength gNorm gNormSq
    rw [hη₁_deriv]
    simp [Real.sqrt_sq Real.pi_pos.le]
  have hη₂_len : curveLength flatMetric η₂ = Real.pi := by
    unfold curveLength gNorm gNormSq
    rw [hη₂_deriv]
    simp [neg_sq, Real.sqrt_sq Real.pi_pos.le]
  have hη₁_short : IsShortestGeodesic flatMetric (0, 0, 0) (Real.pi, 0, 0) η₁ := by
    refine ⟨⟨fun s _ => hη₁_deriv ▸ hη₁_d s, hη₁_deriv ▸ continuousOn_const⟩,
      by simp [η₁], ⟨(0, 0, 0), by unfold η₁ t3Shift; ext <;> (push_cast; ring)⟩, ?_, ?_⟩
    · intro s _; rw [hη₁_len, hη₁_deriv]; unfold gNorm gNormSq; simp [Real.sqrt_sq Real.pi_pos.le]
    · intro η k hη h0 h1; rw [hη₁_len]; exact hlen_ge_pi η k hη h0 h1
  have hη₂_short : IsShortestGeodesic flatMetric (0, 0, 0) (Real.pi, 0, 0) η₂ := by
    refine ⟨⟨fun s _ => hη₂_deriv ▸ hη₂_d s, hη₂_deriv ▸ continuousOn_const⟩,
      by simp [η₂], ⟨(-1, 0, 0), by unfold η₂ t3Shift; ext <;> (push_cast; ring)⟩, ?_, ?_⟩
    · intro s _; rw [hη₂_len, hη₂_deriv]; unfold gNorm gNormSq; simp [neg_sq, Real.sqrt_sq Real.pi_pos.le]
    · intro η k hη h0 h1; rw [hη₂_len]; exact hlen_ge_pi η k hη h0 h1
  have heq1 := hγ.2 η₁ hη₁_short (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have heq2 := hγ.2 η₂ hη₂_short (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
  have h12 : (η₁ (1 / 2)).1 = (η₂ (1 / 2)).1 := congrArg Prod.fst (heq1.trans heq2.symm)
  dsimp only [η₁, η₂] at h12
  linarith [Real.pi_pos]

theorem sanity_pos_pursuitLoop_const :
    pursuitLoop 1 (by omega) (fun _ _ _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) 0 0 = (0, 0, 0) := by
  simp [pursuitLoop]

theorem sanity_neg_pursuitLoop_const :
    pursuitLoop 1 (by omega) (fun _ _ _ => ((0 : ℝ), (0 : ℝ), (0 : ℝ))) 0 0 ≠ (1, 0, 0) := by
  rw [sanity_pos_pursuitLoop_const]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

theorem sanity_pos_convergesModRot_flat :
    ConvergesModRot flatMetric (fun _ _ => (0, 0, 0)) (fun _ => (0, 0, 0)) := by
  have hdist0 : t3Dist flatMetric (0, 0, 0) (0, 0, 0) = 0 := by
    refine le_antisymm ?_ ?_
    · have hle := t3Dist_le_of_t3Shift (M := flatMetric)
        (fun _ => by change (1 : ℝ) ≤ 2; norm_num) (0, 0, 0) (0, 0, 0) (0, 0, 0)
      simp only [t3Shift, Int.cast_zero, mul_zero, add_zero, sub_self, abs_zero] at hle
      linarith
    · have h0 := distS1_nonneg (0 : ℝ) 0
      exact le_trans h0 (distS1_le_t3Dist flatMetric (0, 0, 0) (0, 0, 0))
  intro ε hε
  refine ⟨0, fun _ _ => ⟨0, fun _ _ => ?_⟩⟩
  simpa [hdist0] using hε

theorem sanity_neg_convergesModRot_antipodal :
    ¬ ConvergesModRot flatMetric (fun _ _ => (0, 0, 0)) (fun _ => (0, Real.pi, 0)) := by
  intro h
  obtain ⟨T, hT⟩ := h Real.pi Real.pi_pos
  obtain ⟨c, hc⟩ := hT T le_rfl
  have hlt := hc 0 (by norm_num)
  exact sanity_antipodal_y_dist_not_lt_pi flatMetric hlt

theorem sanity_neg_chiCutoff_zero : chiCutoff 0 ≠ 0 := by
  rw [sanity_chiCutoff_values.1]
  norm_num

theorem sanity_neg_wrapPi_zero : wrapPi 0 ≠ 1 := by
  rw [sanity_gekhtmanWarp_at_zero.1]
  norm_num

theorem sanity_pos_baseGrad_const :
    baseGrad (fun _ : BasePoint => (1 : ℝ)) (0, 0) = (0, 0) := by
  simp [baseGrad]

theorem sanity_neg_baseGrad_const :
    baseGrad (fun _ : BasePoint => (1 : ℝ)) (0, 0) ≠ (1, 0) := by
  rw [sanity_pos_baseGrad_const]
  intro h
  have := congrArg Prod.fst h
  norm_num at this

end GekhtmanPursuit.Sanity
