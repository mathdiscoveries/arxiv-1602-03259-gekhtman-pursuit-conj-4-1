/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit.InjRadius

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sequences

/-!
# Global Cyclic Pursuit Dynamics, Phase Trapping, and Refutation of Conjecture 4.1

Constructs, for some `N ≥ 3`, a global symmetric `N`-agent cyclic geodesic pursuit flow on
`(T³, M)` (`M.warp = gekhtmanWarp`), proves that the chosen trajectory stays in the strip
`5π/4 ≤ y(t) - 1 / x(t) ≤ 17π/12` with `0 < x(t) < ε₀`, deduces `y(t) → +∞` and
`x(t) → 0⁺` (`cyclic_pursuit_infinite_winding`), proves that the concatenated pursuit loop
joins at the agents modulo the lattice and runs at piecewise constant speed on its `N`
parameter pieces (`pursuitLoop_piecewise_constant_speed`), proves that for every base level `y*`
there exist times `t_k → +∞` and a fiber phase `z*` along which the concatenated
pursuit loops `β^t` converge uniformly on `[0, 1]` to the fiber closed geodesic
`s ↦ (0, y*, z* + 2π s)`, and proves failure of convergence modulo rotations of
the parameter circle to any loop `α` on `T³` (proved in
`refutation_gekhtman_conjecture_4_1`).
-/

@[expose] public section

namespace GekhtmanPursuit

open scoped Topology NNReal
open MeasureTheory Filter Set

/-! ## Global Autonomous ODE Existence on `[0, ∞)` -/

/-- Helper: `[0, T]` belongs to `𝓝[≥] t` whenever `0 ≤ t < T`. -/
lemma Icc_mem_nhdsGE_of_Ico {a b t : ℝ} (ht : t ∈ Set.Ico a b) :
    Set.Icc a b ∈ 𝓝[Set.Ici t] t :=
  mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, ht.2, fun y hy => ⟨le_trans ht.1 hy.2, le_of_lt hy.1⟩⟩

/-- Global existence of a `C¹` forward trajectory on `[0, ∞)` for a globally Lipschitz
autonomous vector field on `T3Point` bounded in norm by 1. -/
lemma exists_global_autonomous_ODE {f : T3Point → T3Point} {K : ℝ≥0}
    (hK : LipschitzWith K f) (hbound : ∀ p : T3Point, ‖f p‖ ≤ 1) (p₀ : T3Point) :
    ∃ φ : ℝ → T3Point,
      φ 0 = p₀ ∧
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt φ (f (φ t)) (Set.Ici (0 : ℝ)) t) ∧
      (∀ t : ℝ, 0 < t → HasDerivAt φ (f (φ t)) t) := by
  -- Solve the IVP on `[0, m + 1]` for every `m : ℕ` via `IsPicardLindelof`.
  have hloc : ∀ m : ℕ, ∃ ψ : ℝ → T3Point,
      ψ 0 = p₀ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1),
        HasDerivWithinAt ψ (f (ψ t)) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t := by
    intro m
    let T : ℝ := (m : ℝ) + 1
    have hT_pos : 0 < T := by positivity
    let a : ℝ≥0 := ⟨T, hT_pos.le⟩
    let t₀ : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, hT_pos.le⟩
    have hPL : IsPicardLindelof (fun _ : ℝ => f) t₀ p₀ a 0 1 K :=
      { lipschitzOnWith := fun _ _ => hK.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ p _ => by simpa using hbound p
        mul_max_le := by
          change (1 : ℝ) * max (T - 0) (0 - 0) ≤ T - 0
          rw [sub_zero, sub_self, max_eq_left hT_pos.le, one_mul] }
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose sol hsol0 hsolD using hloc
  -- Any two local solutions `sol m` and `sol n` (`m ≤ n`) agree on `[0, m + 1]`.
  have hagree : ∀ m n : ℕ, m ≤ n →
      Set.EqOn (sol m) (sol n) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) := by
    intro m n hmn
    have hmnR : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    refine ODE_solution_unique_of_mem_Icc_right (K := K) (v := fun _ => f) (s := fun _ => Set.univ)
      (fun _ _ => hK.lipschitzOnWith)
      (fun t ht => (hsolD m t ht).continuousWithinAt)
      (fun t ht => (hsolD m t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_Ico ht))
      (fun _ _ => Set.mem_univ _)
      (fun t ht => (hsolD n t ⟨ht.1, le_trans ht.2 hmnR⟩).continuousWithinAt.mono
        (fun s hs => ⟨hs.1, le_trans hs.2 hmnR⟩))
      (fun t ht => (hsolD n t ⟨ht.1, le_trans ht.2.le hmnR⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_Ico ⟨ht.1, lt_of_lt_of_le ht.2 hmnR⟩))
      (fun _ _ => Set.mem_univ _)
      (by rw [hsol0 m, hsol0 n])
  -- Patch the compatible family into a single global trajectory `φ`.
  let φ : ℝ → T3Point := fun t => sol (Nat.floor (max 0 t)) t
  have hφ_eq : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) ((m : ℝ) + 1) → φ t = sol m t := by
    intro m t ht
    let k : ℕ := Nat.floor (max 0 t)
    have hmax : max 0 t = t := max_eq_right ht.1
    have htk : t < (k : ℝ) + 1 := by
      dsimp only [k]; rw [hmax]; exact Nat.lt_floor_add_one t
    by_cases hkm : k ≤ m
    · exact hagree k m hkm ⟨ht.1, htk.le⟩
    · have hmk : m ≤ k := Nat.le_of_not_ge hkm
      exact (hagree m k hmk ht).symm
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hφ_eq 0 0 ⟨le_rfl, by norm_num⟩, hsol0 0]
  · intro t ht
    let m : ℕ := Nat.floor t + 1
    have htm : t < (m : ℝ) + 1 := by
      have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [m]; push_cast; linarith
    have hD := hsolD m t ⟨ht, htm.le⟩
    have hD' : HasDerivWithinAt φ (f (φ t)) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t := by
      rw [hφ_eq m t ⟨ht, htm.le⟩]
      exact hD.congr (fun s hs => hφ_eq m s hs) (hφ_eq m t ⟨ht, htm.le⟩)
    by_cases ht0 : t = 0
    · subst ht0
      exact hD'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_Ico ⟨le_rfl, by positivity⟩)
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      exact (hD'.hasDerivAt (Icc_mem_nhds ht_pos htm)).hasDerivWithinAt
  · intro t ht_pos
    let m : ℕ := Nat.floor t + 1
    have htm : t < (m : ℝ) + 1 := by
      have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      dsimp only [m]; push_cast; linarith
    have hD := hsolD m t ⟨ht_pos.le, htm.le⟩
    have hD' : HasDerivWithinAt φ (f (φ t)) (Set.Icc (0 : ℝ) ((m : ℝ) + 1)) t := by
      rw [hφ_eq m t ⟨ht_pos.le, htm.le⟩]
      exact hD.congr (fun s hs => hφ_eq m s hs) (hφ_eq m t ⟨ht_pos.le, htm.le⟩)
    exact hD'.hasDerivAt (Icc_mem_nhds ht_pos htm)

/-! ## Exact Trigonometric Sign Margins on the Phase Strip `[5π/4, 17π/12]` -/

/-- Left phase boundary `A = 5π / 4`. -/
noncomputable def phaseA : ℝ := 5 * Real.pi / 4

/-- Right phase boundary `B = 17π / 12`. -/
noncomputable def phaseB : ℝ := 17 * Real.pi / 12

lemma phaseA_lt_phaseB : phaseA < phaseB := by
  unfold phaseA phaseB
  linarith [Real.pi_pos]

lemma sin_phaseA : Real.sin phaseA = -(Real.sqrt 2 / 2) := by
  have h : phaseA = Real.pi / 4 + Real.pi := by unfold phaseA; ring
  rw [h, Real.sin_add_pi, Real.sin_pi_div_four]

lemma cos_phaseA : Real.cos phaseA = -(Real.sqrt 2 / 2) := by
  have h : phaseA = Real.pi / 4 + Real.pi := by unfold phaseA; ring
  rw [h, Real.cos_add_pi, Real.cos_pi_div_four]

lemma sin_phaseB : Real.sin phaseB = -((Real.sqrt 6 + Real.sqrt 2) / 4) := by
  have h1 : phaseB = (Real.pi / 4 + Real.pi / 6) + Real.pi := by unfold phaseB; ring
  rw [h1, Real.sin_add_pi, Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_six,
    Real.cos_pi_div_four, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

lemma cos_phaseB : Real.cos phaseB = -((Real.sqrt 6 - Real.sqrt 2) / 4) := by
  have h1 : phaseB = (Real.pi / 4 + Real.pi / 6) + Real.pi := by unfold phaseB; ring
  rw [h1, Real.cos_add_pi, Real.cos_add, Real.cos_pi_div_four, Real.cos_pi_div_six,
    Real.sin_pi_div_four, Real.sin_pi_div_six]
  have h6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linarith

/-- On `[5π/4, 17π/12]`, `cos u ≤ -1 / 4`. -/
lemma cos_le_neg_quarter_on_strip {u : ℝ} (hu : u ∈ Set.Icc phaseA phaseB) :
    Real.cos u ≤ -(1 / 4 : ℝ) := by
  have hmono : MonotoneOn Real.cos (Set.Icc Real.pi (2 * Real.pi)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) Real.continuous_cos.continuousOn
      Real.differentiable_cos.differentiableOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [Real.deriv_cos]
    have h1 : Real.sin (t - Real.pi) = -Real.sin t := by
      have := Real.sin_add_pi (t - Real.pi)
      simpa using this.symm
    rw [← h1]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  have hu_in : u ∈ Set.Icc Real.pi (2 * Real.pi) := by
    have hp := Real.pi_pos
    unfold phaseA phaseB at hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hB_in : phaseB ∈ Set.Icc Real.pi (2 * Real.pi) := by
    have hp := Real.pi_pos
    unfold phaseB
    exact ⟨by linarith, by linarith⟩
  have hle : Real.cos u ≤ Real.cos phaseB := hmono hu_in hB_in hu.2
  rw [cos_phaseB] at hle
  -- Prove `(√6 - √2) / 4 > 1 / 4`, i.e., `√6 > 1 + √2`.
  have hsqrt : (1 : ℝ) < Real.sqrt 6 - Real.sqrt 2 := by
    have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hs6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h1 : 2 * Real.sqrt 2 < 3 := by nlinarith
    nlinarith
  linarith

/-- At `phaseA = 5π/4`, `H(A) = 1 + (4/5)(sin A + cos A) ≤ -1/10`. -/
lemma H_phaseA_le :
    1 + (4 / 5 : ℝ) * (Real.sin phaseA + Real.cos phaseA) ≤ -(1 / 10 : ℝ) := by
  rw [sin_phaseA, cos_phaseA]
  have hs2 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

/-- At `phaseB = 17π/12`, `H(B) = 1 + (4/5)(sin B + cos B) ≥ 1/100`. -/
lemma H_phaseB_ge :
    (1 / 100 : ℝ) ≤ 1 + (4 / 5 : ℝ) * (Real.sin phaseB + Real.cos phaseB) := by
  rw [sin_phaseB, cos_phaseB]
  have hs6 : Real.sqrt 6 < 99 / 40 := by
    have h0 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    nlinarith
  linarith

/-! ## Left-Derivative Barrier Lemma -/

/-- If `f` has strictly positive derivative at `T > 0`, then `f(t) < f(T)` for some `t ∈ (0, T)`. -/
lemma exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hd : HasDerivAt f c T) (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ t < T ∧ f t < f T := by
  have htend := hd.tendsto_slope
  have hev := htend.eventually (Ioi_mem_nhds hc)
  rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let r : ℝ := min (T / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hT) (half_pos hδ)
  have hr_lt_T : r < T := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨T - r, by linarith, by linarith, ?_⟩
  have hmem : T - r ∈ Metric.ball T δ := by
    rw [Metric.mem_ball, Real.dist_eq, show (T - r) - T = -r by ring, abs_neg, abs_of_pos hr_pos]
    exact hr_lt_δ
  have hne : T - r ≠ T := by linarith
  have hpos : 0 < slope f T (T - r) := hball ⟨hmem, hne⟩
  rw [slope_def_field, show (T - r) - T = -r by ring] at hpos
  have hneg : (f (T - r) - f T) / (-r) * (-r) < 0 := by nlinarith
  rw [div_mul_cancel₀ _ (by linarith : (-r) ≠ 0)] at hneg
  linarith

/-- If `f` has strictly negative derivative at `T > 0`, then `f(T) < f(t)` for some `t ∈ (0, T)`. -/
lemma exists_gt_of_hasDerivAt_neg {f : ℝ → ℝ} {T c : ℝ}
    (hT : 0 < T) (hd : HasDerivAt f c T) (hc : c < 0) :
    ∃ t : ℝ, 0 < t ∧ t < T ∧ f T < f t := by
  obtain ⟨t, ht0, htT, hlt⟩ := exists_lt_of_hasDerivAt_pos hT hd.neg (neg_pos.mpr hc)
  simp only [Pi.neg_apply] at hlt
  exact ⟨t, ht0, htT, by linarith⟩

/-! ## Core Symmetric Pursuit Construction (for `cyclic_pursuit_infinite_winding` & refutation) -/

/-- Structured witness bundle for the symmetric cyclic pursuit orbit on `(T³, M)`. -/
structure PursuitOrbitWitness (M : WarpedMetric) where
  B : MetricBounds M
  hA2 : B.Amax = 2
  N : ℕ
  hN3 : 3 ≤ N
  hh_pos : 0 < 2 * Real.pi / (N : ℝ)
  hsmall : (2 * Real.pi / (N : ℝ)) ^ 2 * B.Kbvp ≤ 1 / 2
  hconv : (2 * Real.pi / (N : ℝ)) ^ 2 * B.Amax ^ 4 * (12 * B.M1 ^ 2 + 4 * B.M2) ≤ 1
  hshort : (2 * Real.pi / (N : ℝ)) * (B.Amax + 1) < 2 * Real.pi
  x : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  seg : Fin N → ℝ → ℝ → T3Point
  hseg_eq : ∀ i t s, seg i t s =
    geoCurve B hh_pos.le hsmall (x t, y t) (z t + (i.1 : ℝ) * (2 * Real.pi / (N : ℝ))) s
  hpursuit : IsCyclicPursuit M N (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN3)
    (fun i t => (x t, y t, z t + (i.1 : ℝ) * (2 * Real.pi / (N : ℝ)))) seg
  hlen_lo : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, 2 * Real.pi / (N : ℝ) ≤ curveLength M (seg i t)
  hx_pos : ∀ t : ℝ, 0 ≤ t → 0 < x t
  hy_le_lin : ∀ t : ℝ, 0 ≤ t → y t ≤ y 0 + t
  hy_cont : ContinuousOn y (Set.Ici (0 : ℝ))
  hy_top : Filter.Tendsto y Filter.atTop Filter.atTop
  hx_zero : Filter.Tendsto x Filter.atTop (nhds 0)

set_option maxHeartbeats 800000 in
/-- For `M.warp = gekhtmanWarp`, constructs a `PursuitOrbitWitness M` for a symmetric orbit.
The proof uses `hGood_all` to show that the chosen trajectory stays in the phase strip. -/
lemma build_pursuit_orbit (M : WarpedMetric) (hM : M.warp = gekhtmanWarp) :
    Nonempty (PursuitOrbitWitness M) := by
  obtain ⟨B, hA2⟩ := exists_metricBounds_gekhtman M hM
  obtain ⟨r_inj, hr_inj⟩ := exists_hasInjRadius B
  obtain ⟨N₁, hN₁3, hN₁⟩ := exists_N0_for_bounds B
  obtain ⟨N₂, _, hN₂⟩ := pursuit_velocity_asymptotic M hM
  let N₃ : ℕ := Nat.ceil (4 * Real.pi / r_inj) + 1
  let N : ℕ := max (max N₁ N₂) N₃
  have hN1_le : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN2_le : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN3_le : N₃ ≤ N := le_max_right _ _
  have hN3 : 3 ≤ N := le_trans hN₁3 hN1_le
  have hNpos : 0 < N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN3
  let h : ℝ := 2 * Real.pi / (N : ℝ)
  obtain ⟨hh_pos, hsmall, hconv, hshort⟩ := hN₁ N hN1_le
  have h2h_lt_rinj : 2 * h < r_inj := by
    have hr_pos : 0 < r_inj := hr_inj.1
    have hceil : 4 * Real.pi / r_inj ≤ (Nat.ceil (4 * Real.pi / r_inj) : ℝ) := Nat.le_ceil _
    have hN3_cast : (N₃ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3_le
    have hN_gt : 4 * Real.pi / r_inj < (N : ℝ) := by
      dsimp only [N₃] at hN3_cast
      push_cast at hN3_cast
      linarith
    have hmul : 4 * Real.pi < (N : ℝ) * r_inj := (div_lt_iff₀ hr_pos).mp hN_gt
    have hNposR : (0 : ℝ) < (N : ℝ) := by positivity
    have h2h : 2 * h = 4 * Real.pi / (N : ℝ) := by dsimp only [h]; ring
    rw [h2h, div_lt_iff₀ hNposR]
    linarith
  -- Obtain `ε_asymp > 0` for `δ = h / 1000` from `pursuit_velocity_asymptotic`.
  obtain ⟨ε_asymp, hε_asymp_pos, hε_asymp⟩ := hN₂ N hN2_le (h / 1000) (by positivity)
  let ε₀ : ℝ := min (1 / 10) ε_asymp
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) hε_asymp_pos
  have hε₀_le : ε₀ ≤ 1 / 10 := min_le_left _ _
  have hε₀_asymp : ε₀ ≤ ε_asymp := min_le_right _ _
  -- Initial state strictly inside the strip `0 < x₀ < ε₀`, `phaseA < y₀ - 1 / x₀ < phaseB`.
  let x₀ : ℝ := ε₀ / 2
  let y₀ : ℝ := 1 / x₀ + (phaseA + phaseB) / 2
  have hx₀_pos : 0 < x₀ := half_pos hε₀_pos
  have hx₀_lt : x₀ < ε₀ := half_lt_self hε₀_pos
  -- Global ODE trajectory for `p ↦ pursuitVel B hh_pos.le hsmall (p.1, p.2.1)` starting at `(x₀, y₀, 0)`.
  let V : T3Point → T3Point := fun p => pursuitVel B hh_pos.le hsmall (p.1, p.2.1)
  obtain ⟨K_lip, hK_lip⟩ := pursuitVel_lipschitz B hh_pos hsmall hconv hshort
  have hV_bound : ∀ p : T3Point, ‖V p‖ ≤ 1 := by
    intro p
    have h1 := pursuitVel_norm_le_one B hh_pos hsmall hconv hshort (p.1, p.2.1)
    rw [← dist_zero_right, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    exact max_le h1.1 (max_le h1.2.1 h1.2.2)
  obtain ⟨φ, hφ0, hφ_ici, hφ_pos⟩ := exists_global_autonomous_ODE hK_lip hV_bound (x₀, y₀, 0)
  let x : ℝ → ℝ := fun t => (φ t).1
  let y : ℝ → ℝ := fun t => (φ t).2.1
  let z : ℝ → ℝ := fun t => (φ t).2.2
  have hx0_eq : x 0 = x₀ := by simp [x, hφ0]
  have hy0_eq : y 0 = y₀ := by simp [y, hφ0]
  have hφ_cont : ContinuousOn φ (Set.Ici (0 : ℝ)) := fun t ht =>
    (hφ_ici t ht).continuousWithinAt
  have hx_cont : ContinuousOn x (Set.Ici (0 : ℝ)) := continuous_fst.comp_continuousOn hφ_cont
  have hy_cont : ContinuousOn y (Set.Ici (0 : ℝ)) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hφ_cont
  have hx_pos_d : ∀ t : ℝ, 0 < t → HasDerivAt x (V (φ t)).1 t := fun t ht =>
    (hφ_pos t ht).fst
  have hy_pos_d : ∀ t : ℝ, 0 < t → HasDerivAt y (V (φ t)).2.1 t := fun t ht =>
    (hφ_pos t ht).snd.fst
  -- Linear upper bound `y t ≤ y 0 + t` on `[0, ∞)` from `y'(t) ≤ 1`.
  have hy_le_lin : ∀ t : ℝ, 0 ≤ t → y t ≤ y 0 + t := by
    intro t ht
    have hmono : MonotoneOn (fun s => y 0 + s - y s) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((continuousOn_const.add continuousOn_id).sub hy_cont)
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (((hasDerivAt_const s (y 0)).add (hasDerivAt_id s)).sub
            (hy_pos_d s hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          have hd : HasDerivAt (fun u => y 0 + u - y u) (0 + 1 - (V (φ s)).2.1) s :=
            ((hasDerivAt_const s (y 0)).add (hasDerivAt_id s)).sub (hy_pos_d s hs)
          rw [hd.deriv]
          have hbd := (pursuitVel_norm_le_one B hh_pos hsmall hconv hshort (x s, y s)).2.1
          have hle1 : (V (φ s)).2.1 ≤ 1 := (abs_le.mp hbd).2
          linarith)
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simp only [add_zero, sub_self] at hle
    linarith
  -- Pointwise velocity inequalities for any point `(xx, yy)` with `0 < xx < ε₀`.
  have hvel_est : ∀ (xx yy : ℝ), 0 < xx → xx < ε₀ →
      |(V (xx, yy, 0)).1 + (h / 2) * (baseGrad M.warp (xx, yy)).1| ≤ (h / 1000) * Real.exp (-1 / xx) ∧
      |(V (xx, yy, 0)).2.1 + (h / 2) * (baseGrad M.warp (xx, yy)).2| ≤ (h / 1000) * Real.exp (-1 / xx) := by
    intro xx yy hxx0 hxxε
    have hgeo := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort (xx, yy) 0).1.1
    have h := hε_asymp xx yy 0 (geoCurve B hh_pos.le hsmall (xx, yy) 0) hxx0
      (lt_of_lt_of_le hxxε hε₀_asymp) hgeo
    have hv1 : (V (xx, yy, 0)).1 =
        (deriv (geoCurve B hh_pos.le hsmall (xx, yy) 0) 0).1 /
          curveLength M (geoCurve B hh_pos.le hsmall (xx, yy) 0) := by
      simp [V, pursuitVel, div_eq_inv_mul]
    have hv2 : (V (xx, yy, 0)).2.1 =
        (deriv (geoCurve B hh_pos.le hsmall (xx, yy) 0) 0).2.1 /
          curveLength M (geoCurve B hh_pos.le hsmall (xx, yy) 0) := by
      simp [V, pursuitVel, div_eq_inv_mul]
    rw [hv1, hv2]
    exact h
  have hvel_strip_y : ∀ (xx yy : ℝ), 0 < xx → xx < ε₀ →
      yy - 1 / xx ∈ Set.Icc phaseA phaseB →
      (h / 20) * Real.exp (-1 / xx) ≤ (V (xx, yy, 0)).2.1 := by
    intro xx yy hxx0 hxxε hpsi
    have h2 := (hvel_est xx yy hxx0 hxxε).2
    have hgrad : (baseGrad M.warp (xx, yy)).2 =
        (4 / 5 : ℝ) * Real.exp (-1 / xx) * Real.cos (yy - 1 / xx) := by
      rw [hM, baseGrad_gekhtmanWarp_small hxx0 (by linarith)]
    rw [hgrad] at h2
    have hcos := cos_le_neg_quarter_on_strip hpsi
    have hE : 0 < Real.exp (-1 / xx) := Real.exp_pos _
    have hlo := (abs_le.mp h2).1
    have hpos_he : 0 < h * Real.exp (-1 / xx) := mul_pos hh_pos hE
    have hterm : h / 2 * (4 / 5 * Real.exp (-1 / xx) * Real.cos (yy - 1 / xx)) ≤
        -(1 / 10 : ℝ) * (h * Real.exp (-1 / xx)) := by
      have hm := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)))
      have hr1 : h / 2 * (4 / 5 * Real.exp (-1 / xx) * Real.cos (yy - 1 / xx)) =
          (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) * Real.cos (yy - 1 / xx) := by ring
      have hr2 : (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) * (-(1 / 4 : ℝ)) =
          -(1 / 10 : ℝ) * (h * Real.exp (-1 / xx)) := by ring
      linarith only [hm, hr1, hr2]
    have hr3 : h / 20 * Real.exp (-1 / xx) = (1 / 20 : ℝ) * (h * Real.exp (-1 / xx)) := by ring
    have hr4 : -(h / 1000 * Real.exp (-1 / xx)) = -(1 / 1000 : ℝ) * (h * Real.exp (-1 / xx)) := by ring
    linarith only [hlo, hterm, hpos_he, hr3, hr4]
  have hvel_strip_psi_A : ∀ (xx yy : ℝ), 0 < xx → xx < ε₀ →
      yy - 1 / xx = phaseA →
      0 < (V (xx, yy, 0)).2.1 + (V (xx, yy, 0)).1 / xx ^ 2 := by
    intro xx yy hxx0 hxxε hpsiA
    have hy_pos : (h / 20) * Real.exp (-1 / xx) ≤ (V (xx, yy, 0)).2.1 :=
      hvel_strip_y xx yy hxx0 hxxε ⟨hpsiA.ge, hpsiA.le.trans phaseA_lt_phaseB.le⟩
    have h1 := (hvel_est xx yy hxx0 hxxε).1
    have hgrad : (baseGrad M.warp (xx, yy)).1 =
        Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseA + Real.cos phaseA)) / xx ^ 2 := by
      rw [hM, baseGrad_gekhtmanWarp_small hxx0 (by linarith)]
      dsimp only
      rw [hpsiA]
    rw [hgrad] at h1
    have hHA := H_phaseA_le
    have hE : 0 < Real.exp (-1 / xx) := Real.exp_pos _
    have hx2_pos : 0 < xx ^ 2 := sq_pos_of_pos hxx0
    have hx2_lt : xx ^ 2 < 1 := by nlinarith
    have hlo := (abs_le.mp h1).1
    have hvx_ge : (h / 20) * (Real.exp (-1 / xx) / xx ^ 2) - (h / 1000) * Real.exp (-1 / xx) ≤
        (V (xx, yy, 0)).1 := by
      have hterm : (h / 20) * (Real.exp (-1 / xx) / xx ^ 2) ≤
          -(h / 2) * (Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseA + Real.cos phaseA)) / xx ^ 2) := by
        have hpos_f : 0 < (h / 2) * (Real.exp (-1 / xx) / xx ^ 2) := by positivity
        have hrew : -(h / 2) * (Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseA + Real.cos phaseA)) / xx ^ 2) =
            ((h / 2) * (Real.exp (-1 / xx) / xx ^ 2)) * (-(1 + (4 / 5 : ℝ) * (Real.sin phaseA + Real.cos phaseA))) := by ring
        rw [hrew]
        nlinarith
      linarith
    have hvx_pos : 0 < (V (xx, yy, 0)).1 := by
      have h1' : Real.exp (-1 / xx) < Real.exp (-1 / xx) / xx ^ 2 := by
        rw [lt_div_iff₀ hx2_pos]; nlinarith
      nlinarith
    have hdiv_pos : 0 < (V (xx, yy, 0)).1 / xx ^ 2 := div_pos hvx_pos hx2_pos
    nlinarith
  have hvel_strip_psi_B : ∀ (xx yy : ℝ), 0 < xx → xx < ε₀ →
      yy - 1 / xx = phaseB →
      (V (xx, yy, 0)).2.1 + (V (xx, yy, 0)).1 / xx ^ 2 < 0 := by
    intro xx yy hxx0 hxxε hpsiB
    obtain ⟨h1, h2⟩ := hvel_est xx yy hxx0 hxxε
    have hgrad1 : (baseGrad M.warp (xx, yy)).1 =
        Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseB + Real.cos phaseB)) / xx ^ 2 := by
      rw [hM, baseGrad_gekhtmanWarp_small hxx0 (by linarith)]
      dsimp only
      rw [hpsiB]
    have hgrad2 : (baseGrad M.warp (xx, yy)).2 =
        (4 / 5 : ℝ) * Real.exp (-1 / xx) * Real.cos phaseB := by
      rw [hM, baseGrad_gekhtmanWarp_small hxx0 (by linarith)]
      dsimp only
      rw [hpsiB]
    rw [hgrad1] at h1
    rw [hgrad2] at h2
    have hHB := H_phaseB_ge
    have hE : 0 < Real.exp (-1 / xx) := Real.exp_pos _
    have hx2_pos : 0 < xx ^ 2 := sq_pos_of_pos hxx0
    have hx4_pos : 0 < xx ^ 4 := pow_pos hxx0 4
    have hhi1 := (abs_le.mp h1).2
    have hhi2 := (abs_le.mp h2).2
    have hcos_bd : |Real.cos phaseB| ≤ 1 := Real.abs_cos_le_one phaseB
    have hvy_le : (V (xx, yy, 0)).2.1 ≤ h * Real.exp (-1 / xx) := by
      have hc1 : -1 ≤ Real.cos phaseB := (abs_le.mp hcos_bd).1
      have hpos_he : 0 < h * Real.exp (-1 / xx) := mul_pos hh_pos hE
      have hterm : -(2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) ≤
          h / 2 * (4 / 5 * Real.exp (-1 / xx) * Real.cos phaseB) := by
        have hm := mul_le_mul_of_nonneg_left hc1 (by positivity : 0 ≤ (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)))
        have hr1 : h / 2 * (4 / 5 * Real.exp (-1 / xx) * Real.cos phaseB) =
            (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) * Real.cos phaseB := by ring
        have hr2 : (2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) * (-1) =
            -(2 / 5 : ℝ) * (h * Real.exp (-1 / xx)) := by ring
        linarith only [hm, hr1, hr2]
      have hr3 : h / 1000 * Real.exp (-1 / xx) = (1 / 1000 : ℝ) * (h * Real.exp (-1 / xx)) := by ring
      linarith only [hhi2, hterm, hpos_he, hr3]
    have hvx_le : (V (xx, yy, 0)).1 ≤
        (h / 1000) * Real.exp (-1 / xx) - (h / 200) * (Real.exp (-1 / xx) / xx ^ 2) := by
      have hterm : (h / 200) * (Real.exp (-1 / xx) / xx ^ 2) ≤
          (h / 2) * (Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseB + Real.cos phaseB)) / xx ^ 2) := by
        have hpos_f : 0 < (h / 2) * (Real.exp (-1 / xx) / xx ^ 2) := by positivity
        have hrew : (h / 2) * (Real.exp (-1 / xx) * (1 + (4 / 5 : ℝ) * (Real.sin phaseB + Real.cos phaseB)) / xx ^ 2) =
            ((h / 2) * (Real.exp (-1 / xx) / xx ^ 2)) * (1 + (4 / 5 : ℝ) * (Real.sin phaseB + Real.cos phaseB)) := by ring
        rw [hrew]
        nlinarith
      linarith
    have hdiv_le : (V (xx, yy, 0)).1 / xx ^ 2 ≤
        (h / 1000) * (Real.exp (-1 / xx) / xx ^ 2) - (h / 200) * (Real.exp (-1 / xx) / xx ^ 4) := by
      have hd := div_le_div_of_nonneg_right hvx_le hx2_pos.le
      have hrew : ((h / 1000) * Real.exp (-1 / xx) - (h / 200) * (Real.exp (-1 / xx) / xx ^ 2)) / xx ^ 2 =
          (h / 1000) * (Real.exp (-1 / xx) / xx ^ 2) - (h / 200) * (Real.exp (-1 / xx) / xx ^ 4) := by
        field_simp [hxx0.ne'] <;> ring
      linarith
    have hxx10 : xx < 1 / 10 := lt_of_lt_of_le hxxε hε₀_le
    have hx2_100 : xx ^ 2 < 1 / 100 := by nlinarith
    have hx4_10000 : xx ^ 4 < 1 / 10000 := by nlinarith
    have hsum_neg : h * Real.exp (-1 / xx) + (h / 1000) * (Real.exp (-1 / xx) / xx ^ 2) -
        (h / 200) * (Real.exp (-1 / xx) / xx ^ 4) < 0 := by
      have hrew : h * Real.exp (-1 / xx) + (h / 1000) * (Real.exp (-1 / xx) / xx ^ 2) -
          (h / 200) * (Real.exp (-1 / xx) / xx ^ 4) =
          h * (Real.exp (-1 / xx) / xx ^ 4) * (xx ^ 4 + xx ^ 2 / 1000 - 1 / 200) := by
        field_simp [hxx0.ne'] <;> ring
      rw [hrew]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    linarith
  -- For this initial condition, prove
  -- `0 < x t < ε₀ ∧ phaseA ≤ y t - 1 / x t ≤ phaseB` for all `t ≥ 0`.
  let Good : ℝ → Prop := fun t =>
    0 < x t ∧ x t < ε₀ ∧ phaseA ≤ y t - 1 / x t ∧ y t - 1 / x t ≤ phaseB
  have hGood_all : ∀ t : ℝ, 0 ≤ t → Good t := by
    by_contra hnot
    let Bad : Set ℝ := {t : ℝ | 0 ≤ t ∧ ¬ Good t}
    have hBad_ne : Bad.Nonempty := by
      by_contra hne
      exact hnot fun t ht => by
        by_contra hbad
        exact hne ⟨t, ht, hbad⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun t ht => ht.1⟩
    let T : ℝ := sInf Bad
    have hT_nn : 0 ≤ T := le_csInf hBad_ne fun t ht => ht.1
    -- Helper: openness of strict interior at any `t₀ ≥ 0` where `0 < x t₀ < ε₀ ∧ phaseA < ψ t₀ < phaseB`.
    have hopen_right : ∀ (t₀ : ℝ), 0 ≤ t₀ →
        0 < x t₀ → x t₀ < ε₀ → phaseA < y t₀ - 1 / x t₀ → y t₀ - 1 / x t₀ < phaseB →
        ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Set.Ico t₀ (t₀ + r), Good t := by
      intro t₀ ht₀ hx1 hx2 hpsi1 hpsi2
      have hxc := hx_cont t₀ ht₀
      have hyc := hy_cont t₀ ht₀
      have hpsic : ContinuousWithinAt (fun t => y t - 1 / x t) (Set.Ici (0 : ℝ)) t₀ :=
        hyc.sub (continuousWithinAt_const.div hxc hx1.ne')
      have h1 : x ⁻¹' Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ :=
        hxc (Ioo_mem_nhds hx1 hx2)
      have h2 : (fun t => y t - 1 / x t) ⁻¹' Set.Ioo phaseA phaseB ∈ 𝓝[Set.Ici (0 : ℝ)] t₀ :=
        hpsic (Ioo_mem_nhds hpsi1 hpsi2)
      have h12 := Filter.inter_mem h1 h2
      rw [Metric.mem_nhdsWithin_iff] at h12
      obtain ⟨r, hr_pos, hr_sub⟩ := h12
      refine ⟨r, hr_pos, fun t ht => ?_⟩
      have hmem : t ∈ Metric.ball t₀ r ∩ Set.Ici (0 : ℝ) := by
        refine ⟨?_, le_trans ht₀ ht.1⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2]
      obtain ⟨⟨hx_lo, hx_hi⟩, ⟨hp_lo, hp_hi⟩⟩ := hr_sub hmem
      exact ⟨hx_lo, hx_hi, hp_lo.le, hp_hi.le⟩
    -- At `t = 0`, `Good` holds strictly, so `T > 0`.
    have hT_pos : 0 < T := by
      have hpsi0_eq : y 0 - 1 / x 0 = (phaseA + phaseB) / 2 := by
        rw [hx0_eq, hy0_eq]; dsimp only [y₀]; ring
      obtain ⟨r, hr_pos, hr_good⟩ := hopen_right 0 le_rfl (hx0_eq ▸ hx₀_pos) (hx0_eq ▸ hx₀_lt)
        (by rw [hpsi0_eq]; linarith [phaseA_lt_phaseB])
        (by rw [hpsi0_eq]; linarith [phaseA_lt_phaseB])
      have hr_le : r ≤ T := le_csInf hBad_ne fun t ht => by
        by_contra hlt
        exact ht.2 (hr_good t ⟨ht.1, by linarith⟩)
      linarith
    -- For every `t ∈ [0, T)`, `Good t` holds.
    have hGood_lt : ∀ t : ℝ, 0 ≤ t → t < T → Good t := by
      intro t ht0 htT
      by_contra hbad
      have hle : T ≤ t := csInf_le hBad_bdd ⟨ht0, hbad⟩
      linarith
    -- On `[0, T]`, `y` is monotone nondecreasing (so `y 0 ≤ y T`).
    have hy_mono_T : MonotoneOn y (Set.Icc (0 : ℝ) T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (hy_cont.mono fun t ht => ht.1)
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hy_pos_d t ht.1).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hy_pos_d t ht.1).deriv]
          have hg := hGood_lt t ht.1.le ht.2
          have hvy := hvel_strip_y (x t) (y t) hg.1 hg.2.1 ⟨hg.2.2.1, hg.2.2.2⟩
          have hE : 0 < Real.exp (-1 / x t) := Real.exp_pos _
          have : (V (φ t)).2.1 = (V (x t, y t, 0)).2.1 := rfl
          rw [this]
          exact le_trans (by positivity) hvy)
    have hy0_le_yT : y 0 ≤ y T := hy_mono_T ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    -- Lower bound `x T ≥ 1 / (y 0 + T - phaseA) > 0`.
    have hden_pos : 0 < y 0 + T - phaseA := by
      rw [hy0_eq]; dsimp only [y₀]
      have h1x : 0 < 1 / x₀ := one_div_pos.mpr hx₀_pos
      linarith [phaseA_lt_phaseB]
    have hxT_pos : 0 < x T := by
      have hbound_lt : ∀ t ∈ Set.Ioo (0 : ℝ) T, 1 / (y 0 + T - phaseA) ≤ x t := by
        intro t ht
        have hg := hGood_lt t ht.1.le ht.2
        have hyl := hy_le_lin t ht.1.le
        have h1x_le : 1 / x t ≤ y 0 + T - phaseA := by linarith [hg.2.2.1, ht.2]
        have hmul := (one_div_le hden_pos hg.1).mpr h1x_le
        exact hmul
      have hxc_T : Tendsto x (𝓝[<] T) (𝓝 (x T)) :=
        ((hx_pos_d T hT_pos).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[<] T, 1 / (y 0 + T - phaseA) ≤ x t :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) hbound_lt
      have hle : 1 / (y 0 + T - phaseA) ≤ x T := ge_of_tendsto hxc_T hev
      exact lt_of_lt_of_le (one_div_pos.mpr hden_pos) hle
    -- Pass `phaseA ≤ y t - 1 / x t ≤ phaseB` to the limit at `t → T⁻`.
    have hpsi_tend : Tendsto (fun t => y t - 1 / x t) (𝓝[<] T) (𝓝 (y T - 1 / x T)) := by
      have h1 : ContinuousAt (fun t => y t - 1 / x t) T :=
        (hy_pos_d T hT_pos).continuousAt.sub
          (continuousAt_const.div (hx_pos_d T hT_pos).continuousAt hxT_pos.ne')
      exact h1.tendsto.mono_left nhdsWithin_le_nhds
    have hpsiT_ge : phaseA ≤ y T - 1 / x T :=
      ge_of_tendsto hpsi_tend (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos)
        fun t ht => (hGood_lt t ht.1.le ht.2).2.2.1)
    have hpsiT_le : y T - 1 / x T ≤ phaseB :=
      le_of_tendsto hpsi_tend (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos)
        fun t ht => (hGood_lt t ht.1.le ht.2).2.2.2)
    -- Strict upper bound `x T < ε₀` from `1 / x T = y T - ψ T ≥ y 0 - phaseB > 1 / ε₀`.
    have hxT_lt : x T < ε₀ := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hBA : (phaseB - phaseA) / 2 < 1 / ε₀ := by
        have h1 : (phaseB - phaseA) / 2 = Real.pi / 12 := by unfold phaseA phaseB; ring
        have h2 : (10 : ℝ) ≤ 1 / ε₀ := by
          rw [le_div_iff₀ hε₀_pos]; linarith
        linarith
      have h1xT : 1 / ε₀ < 1 / x T := by
        have h1x0 : 1 / x₀ = 2 / ε₀ := by dsimp only [x₀]; field_simp [hε₀_pos.ne']
        have hy0_sub : y 0 - phaseB = 2 / ε₀ - (phaseB - phaseA) / 2 := by
          rw [hy0_eq]; dsimp only [y₀]; rw [h1x0]; ring
        have : 2 / ε₀ - 1 / ε₀ = 1 / ε₀ := by ring
        linarith
      exact (one_div_lt_one_div hε₀_pos hxT_pos).mp h1xT
    -- Case split on whether `ψ T = phaseA`, `ψ T = phaseB`, or `phaseA < ψ T < phaseB`.
    by_cases hEqA : y T - 1 / x T = phaseA
    · have hpsi_deriv : HasDerivAt (fun t => y t - 1 / x t)
          ((V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2) T := by
        have hdx : HasDerivAt x (V (φ T)).1 T := hx_pos_d T hT_pos
        have hdy : HasDerivAt y (V (φ T)).2.1 T := hy_pos_d T hT_pos
        have hinv : HasDerivAt (fun t => 1 / x t) (-(V (φ T)).1 / (x T) ^ 2) T := by
          have h1 : (fun t => 1 / x t) = fun t => (x t)⁻¹ := by funext t; rw [one_div]
          rw [h1]
          exact hdx.inv hxT_pos.ne'
        have hsub : HasDerivAt (fun t => y t - 1 / x t)
            ((V (φ T)).2.1 - -(V (φ T)).1 / (x T) ^ 2) T := hdy.sub hinv
        have hrew : (V (φ T)).2.1 - -(V (φ T)).1 / (x T) ^ 2 =
            (V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2 := by ring
        rwa [hrew] at hsub
      have hpos_d : 0 < (V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2 :=
        hvel_strip_psi_A (x T) (y T) hxT_pos hxT_lt hEqA
      obtain ⟨t, ht0, htT, hlt⟩ := exists_lt_of_hasDerivAt_pos hT_pos hpsi_deriv hpos_d
      have hge := (hGood_lt t ht0.le htT).2.2.1
      linarith
    · by_cases hEqB : y T - 1 / x T = phaseB
      · have hpsi_deriv : HasDerivAt (fun t => y t - 1 / x t)
            ((V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2) T := by
          have hdx : HasDerivAt x (V (φ T)).1 T := hx_pos_d T hT_pos
          have hdy : HasDerivAt y (V (φ T)).2.1 T := hy_pos_d T hT_pos
          have hinv : HasDerivAt (fun t => 1 / x t) (-(V (φ T)).1 / (x T) ^ 2) T := by
            have h1 : (fun t => 1 / x t) = fun t => (x t)⁻¹ := by funext t; rw [one_div]
            rw [h1]
            exact hdx.inv hxT_pos.ne'
          have hsub : HasDerivAt (fun t => y t - 1 / x t)
              ((V (φ T)).2.1 - -(V (φ T)).1 / (x T) ^ 2) T := hdy.sub hinv
          have hrew : (V (φ T)).2.1 - -(V (φ T)).1 / (x T) ^ 2 =
              (V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2 := by ring
          rwa [hrew] at hsub
        have hneg_d : (V (φ T)).2.1 + (V (φ T)).1 / (x T) ^ 2 < 0 :=
          hvel_strip_psi_B (x T) (y T) hxT_pos hxT_lt hEqB
        obtain ⟨t, ht0, htT, hgt⟩ := exists_gt_of_hasDerivAt_neg hT_pos hpsi_deriv hneg_d
        have hle := (hGood_lt t ht0.le htT).2.2.2
        linarith
      · -- Strict interior at `T`: `Good` persists onto `[T, T + r)`, contradicting `T = sInf Bad`.
        obtain ⟨r, hr_pos, hr_good⟩ := hopen_right T hT_pos.le hxT_pos hxT_lt
          (lt_of_le_of_ne hpsiT_ge (Ne.symm hEqA)) (lt_of_le_of_ne hpsiT_le hEqB)
        have hTr_le : T + r ≤ T := le_csInf hBad_ne fun t ht => by
          by_contra hlt
          by_cases htT : t < T
          · exact ht.2 (hGood_lt t ht.1 htT)
          · exact ht.2 (hr_good t ⟨not_lt.mp htT, by linarith⟩)
        linarith
  -- Deduce `y(t) → +∞` from `d/dt [exp(y(t))] = exp(y(t)) * y'(t) ≥ (h / 20) * exp(phaseA)`.
  let c₀ : ℝ := (h / 20) * Real.exp phaseA
  have hc₀_pos : 0 < c₀ := by positivity
  have hexp_growth : ∀ t : ℝ, 0 ≤ t → Real.exp (y 0) + c₀ * t ≤ Real.exp (y t) := by
    intro t ht
    have hmono : MonotoneOn (fun s => Real.exp (y s) - c₀ * s) (Set.Ici (0 : ℝ)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        ((Real.continuous_exp.comp_continuousOn hy_cont).sub (continuousOn_const.mul continuousOn_id))
        (fun s hs => by
          rw [interior_Ici] at hs
          exact (((hy_pos_d s hs).exp).sub
            ((hasDerivAt_id s).const_mul c₀)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Ici] at hs
          have hd : HasDerivAt (fun u => Real.exp (y u) - c₀ * u)
              (Real.exp (y s) * (V (φ s)).2.1 - c₀ * 1) s :=
            ((hy_pos_d s hs).exp).sub ((hasDerivAt_id s).const_mul c₀)
          rw [hd.deriv]
          have hg := hGood_all s hs.le
          have hvy := hvel_strip_y (x s) (y s) hg.1 hg.2.1 ⟨hg.2.2.1, hg.2.2.2⟩
          have hexp_le : Real.exp phaseA ≤ Real.exp (y s) * Real.exp (-1 / x s) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [hg.2.2.1, show y s + -1 / x s = y s - 1 / x s by ring])
          have hmul := mul_le_mul_of_nonneg_left hvy (Real.exp_pos (y s)).le
          have hmul2 : c₀ ≤ Real.exp (y s) * ((h / 20) * Real.exp (-1 / x s)) := by
            dsimp only [c₀]
            have h' := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ h / 20)
            have hrew : Real.exp (y s) * ((h / 20) * Real.exp (-1 / x s)) =
                (h / 20) * (Real.exp (y s) * Real.exp (-1 / x s)) := by ring
            linarith only [h', hrew]
          have hVeq : (V (φ s)).2.1 = (V (x s, y s, 0)).2.1 := rfl
          rw [hVeq]
          linarith only [hmul, hmul2])
    have hle := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
    simp only [mul_zero, sub_zero] at hle
    linarith
  have hy_top : Filter.Tendsto y Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨max 0 ((Real.exp M - Real.exp (y 0)) / c₀), fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have htM : (Real.exp M - Real.exp (y 0)) / c₀ ≤ t := le_trans (le_max_right _ _) ht
    have h1 : Real.exp M - Real.exp (y 0) ≤ c₀ * t := by
      have := (div_le_iff₀ hc₀_pos).mp htM
      linarith
    have h2 : Real.exp M ≤ Real.exp (y t) := by linarith [hexp_growth t ht0]
    exact Real.exp_le_exp.mp h2
  -- Deduce `x(t) → 0⁺` from `0 < x t ≤ 1 / (y t - phaseB)` and `y t → +∞`.
  have hx_zero : Filter.Tendsto x Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    rw [Filter.tendsto_atTop_atTop] at hy_top
    obtain ⟨T₁, hT₁⟩ := hy_top (phaseB + 2 / δ)
    refine ⟨max 0 T₁, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_left _ _) ht
    have ht1 : T₁ ≤ t := le_trans (le_max_right _ _) ht
    have hg := hGood_all t ht0
    have hy_big : phaseB + 2 / δ ≤ y t := hT₁ t ht1
    have h1x : 2 / δ ≤ 1 / x t := by linarith [hg.2.2.2]
    have hx_lt : x t < δ := by
      have hle : x t ≤ δ / 2 := by
        have hmul := (le_div_iff₀ hg.1).mp h1x
        have hmul2 := mul_le_mul_of_nonneg_right hmul hδ.le
        rw [show 2 / δ * x t * δ = 2 * x t by field_simp [hδ.ne'], one_mul] at hmul2
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hg.1]
    exact hx_lt
  -- Assemble `seg` and `IsCyclicPursuit`.
  let agent : Fin N → ℝ → T3Point := fun i t => (x t, y t, z t + (i.1 : ℝ) * h)
  let seg : Fin N → ℝ → ℝ → T3Point := fun i t s =>
    geoCurve B hh_pos.le hsmall (x t, y t) (z t + (i.1 : ℝ) * h) s
  have huniq_seg : ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
      IsUniqueShortestGeodesic M (agent i t) (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ t) (seg i t) := by
    intro i t _
    have hgeo := (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort
      (x t, y t) (z t + (i.1 : ℝ) * h)).1
    by_cases hlt : i.1 + 1 < N
    · have hmod : (i.1 + 1) % N = i.1 + 1 := Nat.mod_eq_of_lt hlt
      have hnext : agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ t =
          (x t, y t, (z t + (i.1 : ℝ) * h) + h) := by
        simp only [agent, hmod]
        ext
        · rfl
        · rfl
        · push_cast; ring
      rw [hnext]
      exact hgeo
    · have heq : i.1 + 1 = N := by omega
      have hmod : (i.1 + 1) % N = 0 := by rw [heq, Nat.mod_self]
      have hnext : (x t, y t, (z t + (i.1 : ℝ) * h) + h) =
          t3Shift (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ t) (0, 0, 1) := by
        simp only [agent, hmod, t3Shift, Nat.cast_zero, zero_mul, add_zero, Int.cast_zero,
          Int.cast_one, mul_zero, mul_one]
        have hNh : ((i.1 : ℝ) + 1) * h = 2 * Real.pi := by
          have hNcast : ((i.1 : ℝ) + 1) = (N : ℝ) := by exact_mod_cast heq
          rw [hNcast]
          dsimp only [h]
          exact mul_div_cancel₀ _ (by positivity : (N : ℝ) ≠ 0)
        ext
        · rfl
        · rfl
        · linarith
      rw [hnext] at hgeo
      exact isUniqueShortestGeodesic_t3Shift_right.mp hgeo
  have hpursuit : IsCyclicPursuit M N hNpos agent seg := by
    refine ⟨?_, huniq_seg, ?_, ?_, ?_⟩
    · refine ⟨r_inj, hr_inj, fun i t ht => ?_⟩
      obtain ⟨hC1, h0, ⟨k₀, h1⟩, _, _⟩ := (huniq_seg i t ht).1
      have hbdd : BddBelow {L : ℝ | ∃ (γ : ℝ → T3Point) (m : ℤ × ℤ × ℤ),
          IsC1Curve γ ∧ γ 0 = agent i t ∧
          γ 1 = t3Shift (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ t) m ∧
          L = curveLength M γ} := by
        refine ⟨0, ?_⟩
        rintro L ⟨γ, _, _, _, _, rfl⟩
        exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
      have hdist_le : t3Dist M (agent i t) (agent ⟨(i.1 + 1) % N, Nat.mod_lt _ hNpos⟩ t) ≤
          curveLength M (seg i t) :=
        csInf_le hbdd ⟨seg i t, k₀, hC1, h0, h1, rfl⟩
      have hlen_hi : curveLength M (seg i t) ≤ h * M.warp (x t, y t) :=
        (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort
          (x t, y t) (z t + (i.1 : ℝ) * h)).2.2
      have hwarp_le : M.warp (x t, y t) ≤ 2 := hA2 ▸ B.hwarp_le (x t, y t)
      have hmul : h * M.warp (x t, y t) ≤ 2 * h := by nlinarith [hh_pos]
      linarith
    · intro i t _
      exact lt_of_lt_of_le hh_pos
        (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort
          (x t, y t) (z t + (i.1 : ℝ) * h)).2.1
    · intro i t ht
      have hv_eq : (1 / curveLength M (seg i t)) • deriv (seg i t) 0 = V (φ t) :=
        pursuitVel_eq_for_any_z B hh_pos.le hsmall (x t, y t) (z t + (i.1 : ℝ) * h)
      rw [hv_eq]
      have hd := hφ_ici t ht
      have hconst : HasDerivWithinAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (i.1 : ℝ) * h)) (0, 0, 0)
          (Set.Ici (0 : ℝ)) t := hasDerivWithinAt_const t _ _
      convert hd.add hconst using 1
      · funext s; ext <;> simp [agent, x, y, z]
      · ext <;> simp [V]
    · intro i t ht
      have hv_eq : (1 / curveLength M (seg i t)) • deriv (seg i t) 0 = V (φ t) :=
        pursuitVel_eq_for_any_z B hh_pos.le hsmall (x t, y t) (z t + (i.1 : ℝ) * h)
      rw [hv_eq]
      have hd := hφ_pos t ht
      have hconst : HasDerivAt (fun _ : ℝ => ((0 : ℝ), (0 : ℝ), (i.1 : ℝ) * h)) (0, 0, 0) t :=
        hasDerivAt_const t _
      convert hd.add hconst using 1
      · funext s; ext <;> simp [agent, x, y, z]
      · ext <;> simp [V]
  exact ⟨{
    B := B
    hA2 := hA2
    N := N
    hN3 := hN3
    hh_pos := hh_pos
    hsmall := hsmall
    hconv := hconv
    hshort := hshort
    x := x
    y := y
    z := z
    seg := seg
    hseg_eq := fun _ _ _ => rfl
    hpursuit := hpursuit
    hlen_lo := fun t _ i =>
      (geoCurve_isUniqueShortestGeodesic B hh_pos hsmall hconv hshort
        (x t, y t) (z t + (i.1 : ℝ) * h)).2.1
    hx_pos := fun t ht => (hGood_all t ht).1
    hy_le_lin := hy_le_lin
    hy_cont := hy_cont
    hy_top := hy_top
    hx_zero := hx_zero }⟩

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
  obtain ⟨W⟩ := build_pursuit_orbit M hM
  exact ⟨W.N, W.hN3, W.x, W.y, W.z, W.seg,
    W.hpursuit, W.hlen_lo, W.hx_pos, W.hy_top, W.hx_zero⟩

/-! ## Torus Distance Upper/Lower Bounds & Circle Projection `distS1` -/

/-- Circle distance `d_{S¹}(y₁, y₂) = |wrapPi (y₁ - y₂)|` on `ℝ / 2πℤ`. -/
noncomputable def distS1 (y₁ y₂ : ℝ) : ℝ :=
  |wrapPi (y₁ - y₂)|

/-- Universal minimality of `|wrapPi t|`: for every `t : ℝ` and `m : ℤ`,
`|wrapPi t| ≤ |t - 2π m|`. -/
lemma abs_wrapPi_le_sub_int (t : ℝ) (m : ℤ) :
    |wrapPi t| ≤ |t - 2 * Real.pi * (m : ℝ)| := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let u : ℝ := t / (2 * Real.pi)
  have ht_eq : t = 2 * Real.pi * u := by dsimp only [u]; field_simp [h2pi.ne']
  have h1 : |u - (round u : ℝ)| ≤ |u - (m : ℝ)| := by
    by_cases hm : m = round u
    · subst hm; exact le_rfl
    · have hdiff_ne : m - round u ≠ 0 := sub_ne_zero.mpr hm
      have h1_le : (1 : ℝ) ≤ |(m : ℝ) - (round u : ℝ)| := by
        have : (1 : ℤ) ≤ |m - round u| := Int.one_le_abs hdiff_ne
        exact_mod_cast this
      have hhalf : |u - (round u : ℝ)| ≤ 1 / 2 := abs_sub_round u
      have htri : |(m : ℝ) - (round u : ℝ)| ≤ |(m : ℝ) - u| + |u - (round u : ℝ)| :=
        abs_sub_le (m : ℝ) u (round u : ℝ)
      rw [abs_sub_comm (m : ℝ) u] at htri
      linarith
  have hw_eq : wrapPi t = 2 * Real.pi * (u - (round u : ℝ)) := by
    unfold wrapPi; dsimp only [u]; field_simp [h2pi.ne']
  have hs_eq : t - 2 * Real.pi * (m : ℝ) = 2 * Real.pi * (u - (m : ℝ)) := by
    rw [ht_eq]; ring
  rw [hw_eq, hs_eq, abs_mul (2 * Real.pi), abs_mul (2 * Real.pi), abs_of_pos h2pi]
  exact mul_le_mul_of_nonneg_left h1 h2pi.le

lemma distS1_nonneg (y₁ y₂ : ℝ) : 0 ≤ distS1 y₁ y₂ := abs_nonneg _

lemma distS1_symm (y₁ y₂ : ℝ) : distS1 y₁ y₂ = distS1 y₂ y₁ := by
  have h1 : distS1 y₁ y₂ ≤ distS1 y₂ y₁ := by
    have h := abs_wrapPi_le_sub_int (y₁ - y₂) (-round ((y₂ - y₁) / (2 * Real.pi)))
    have hrew : (y₁ - y₂) - 2 * Real.pi * ((-round ((y₂ - y₁) / (2 * Real.pi)) : ℤ) : ℝ) =
        -(wrapPi (y₂ - y₁)) := by
      unfold wrapPi; push_cast; ring
    rw [hrew, abs_neg] at h
    exact h
  have h2 : distS1 y₂ y₁ ≤ distS1 y₁ y₂ := by
    have h := abs_wrapPi_le_sub_int (y₂ - y₁) (-round ((y₁ - y₂) / (2 * Real.pi)))
    have hrew : (y₂ - y₁) - 2 * Real.pi * ((-round ((y₁ - y₂) / (2 * Real.pi)) : ℤ) : ℝ) =
        -(wrapPi (y₁ - y₂)) := by
      unfold wrapPi; push_cast; ring
    rw [hrew, abs_neg] at h
    exact h
  exact le_antisymm h1 h2

lemma distS1_triangle (a b c : ℝ) : distS1 a c ≤ distS1 a b + distS1 b c := by
  let m : ℤ := round ((a - b) / (2 * Real.pi)) + round ((b - c) / (2 * Real.pi))
  have h := abs_wrapPi_le_sub_int (a - c) m
  have hrew : (a - c) - 2 * Real.pi * (m : ℝ) = wrapPi (a - b) + wrapPi (b - c) := by
    unfold wrapPi; dsimp only [m]; push_cast; ring
  rw [hrew] at h
  exact le_trans h (abs_add_le _ _)

lemma distS1_add_int (a b : ℝ) (m : ℤ) :
    distS1 (a + 2 * Real.pi * (m : ℝ)) b = distS1 a b := by
  unfold distS1
  have h1 : |wrapPi (a + 2 * Real.pi * (m : ℝ) - b)| ≤ |wrapPi (a - b)| := by
    have h := abs_wrapPi_le_sub_int (a + 2 * Real.pi * (m : ℝ) - b) (m + round ((a - b) / (2 * Real.pi)))
    have hrew : (a + 2 * Real.pi * (m : ℝ) - b) -
        2 * Real.pi * ((m + round ((a - b) / (2 * Real.pi)) : ℤ) : ℝ) = wrapPi (a - b) := by
      unfold wrapPi; push_cast; ring
    rwa [hrew] at h
  have h2 : |wrapPi (a - b)| ≤ |wrapPi (a + 2 * Real.pi * (m : ℝ) - b)| := by
    have h := abs_wrapPi_le_sub_int (a - b)
      (round ((a + 2 * Real.pi * (m : ℝ) - b) / (2 * Real.pi)) - m)
    have hrew : (a - b) -
        2 * Real.pi * ((round ((a + 2 * Real.pi * (m : ℝ) - b) / (2 * Real.pi)) - m : ℤ) : ℝ) =
        wrapPi (a + 2 * Real.pi * (m : ℝ) - b) := by
      unfold wrapPi; push_cast; ring
    rwa [hrew] at h
  exact le_antisymm h1 h2

lemma distS1_zero_pi : distS1 0 Real.pi = Real.pi := by
  unfold distS1
  have hle : |wrapPi (0 - Real.pi)| ≤ Real.pi := abs_wrapPi_le_pi _
  have hge : Real.pi ≤ |wrapPi (0 - Real.pi)| := by
    unfold wrapPi
    let m : ℤ := round ((0 - Real.pi) / (2 * Real.pi))
    have hodd : (2 * m + 1 : ℤ) ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |(2 * m + 1 : ℤ)| := by
      have : (1 : ℤ) ≤ |2 * m + 1| := Int.one_le_abs hodd
      exact_mod_cast this
    have hrew : (0 - Real.pi) - 2 * Real.pi * (m : ℝ) = -(Real.pi * ((2 * m + 1 : ℤ) : ℝ)) := by
      push_cast; ring
    change Real.pi ≤ |(0 - Real.pi) - 2 * Real.pi * (m : ℝ)|
    rw [hrew, abs_neg, abs_mul, abs_of_pos Real.pi_pos]
    have h1' : (1 : ℝ) ≤ |((2 * m + 1 : ℤ) : ℝ)| := by exact_mod_cast h1
    nlinarith [Real.pi_pos]
  exact le_antisymm hle hge

/-- Straight-line upper bound on `t3Dist M p q` for any deck shift `k` when `M.warp ≤ 2`. -/
lemma t3Dist_le_of_t3Shift {M : WarpedMetric} (hA2 : ∀ b : BasePoint, M.warp b ≤ 2)
    (p q : T3Point) (k : ℤ × ℤ × ℤ) :
    t3Dist M p q ≤
      |(t3Shift q k).1 - p.1| + |(t3Shift q k).2.1 - p.2.1| + 2 * |(t3Shift q k).2.2 - p.2.2| := by
  let q' := t3Shift q k
  let v : T3Point := (q'.1 - p.1, q'.2.1 - p.2.1, q'.2.2 - p.2.2)
  let η : ℝ → T3Point := fun s => (p.1 + s * v.1, p.2.1 + s * v.2.1, p.2.2 + s * v.2.2)
  have hη_d : ∀ s : ℝ, HasDerivAt η v s := fun s =>
    let h1 : HasDerivAt (fun r => p.1 + r * v.1) v.1 s :=
      (((hasDerivAt_id' s).mul_const v.1).const_add p.1).congr_deriv (by ring)
    let h2 : HasDerivAt (fun r => p.2.1 + r * v.2.1) v.2.1 s :=
      (((hasDerivAt_id' s).mul_const v.2.1).const_add p.2.1).congr_deriv (by ring)
    let h3 : HasDerivAt (fun r => p.2.2 + r * v.2.2) v.2.2 s :=
      (((hasDerivAt_id' s).mul_const v.2.2).const_add p.2.2).congr_deriv (by ring)
    h1.prodMk (h2.prodMk h3)
  have hη_deriv : deriv η = fun _ => v := funext fun s => (hη_d s).deriv
  have hη_C1 : IsC1Curve η := ⟨fun s _ => hη_deriv ▸ hη_d s, hη_deriv ▸ continuousOn_const⟩
  have hη0 : η 0 = p := by simp [η]
  have hη1 : η 1 = t3Shift q k := by simp [η, v, q']
  have hbdd : BddBelow {L : ℝ | ∃ (γ : ℝ → T3Point) (m : ℤ × ℤ × ℤ),
      IsC1Curve γ ∧ γ 0 = p ∧ γ 1 = t3Shift q m ∧ L = curveLength M γ} := by
    refine ⟨0, ?_⟩
    rintro L ⟨γ, _, _, _, _, rfl⟩
    exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.sqrt_nonneg _
  have hle_len : t3Dist M p q ≤ curveLength M η :=
    csInf_le hbdd ⟨η, k, hη_C1, hη0, hη1, rfl⟩
  have hlen_bd : curveLength M η ≤ |v.1| + |v.2.1| + 2 * |v.2.2| := by
    unfold curveLength
    have hcont : Continuous (fun s => gNorm M (η s) (deriv η s)) := by
      rw [hη_deriv]
      have hη_c : Continuous η := (continuous_const.add (continuous_id.mul continuous_const)).prodMk
        ((continuous_const.add (continuous_id.mul continuous_const)).prodMk
          (continuous_const.add (continuous_id.mul continuous_const)))
      have ha_c : Continuous (fun s => M.warp ((η s).1, (η s).2.1)) :=
        M.smooth.continuous.comp ((continuous_fst.comp hη_c).prodMk
          ((continuous_fst.comp continuous_snd).comp hη_c))
      exact Real.continuous_sqrt.comp
        ((continuous_const.add continuous_const).add ((ha_c.pow 2).mul continuous_const))
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1, gNorm M (η s) (deriv η s) ≤ |v.1| + |v.2.1| + 2 * |v.2.2| := by
      intro s _
      rw [hη_deriv]
      unfold gNorm gNormSq
      have ha : M.warp ((η s).1, (η s).2.1) ≤ 2 := hA2 _
      have ha_pos : 0 < M.warp ((η s).1, (η s).2.1) := M.pos _
      have hsq : v.1 ^ 2 + v.2.1 ^ 2 + (M.warp ((η s).1, (η s).2.1)) ^ 2 * v.2.2 ^ 2 ≤
          (|v.1| + |v.2.1| + 2 * |v.2.2|) ^ 2 := by
        have ha2 : (M.warp ((η s).1, (η s).2.1)) ^ 2 ≤ 4 := by nlinarith
        have h1 : (M.warp ((η s).1, (η s).2.1)) ^ 2 * v.2.2 ^ 2 ≤ 4 * |v.2.2| ^ 2 := by
          rw [sq_abs]; exact mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
        rw [show v.1 ^ 2 = |v.1| ^ 2 by rw [sq_abs], show v.2.1 ^ 2 = |v.2.1| ^ 2 by rw [sq_abs]]
        nlinarith [abs_nonneg v.1, abs_nonneg v.2.1, abs_nonneg v.2.2]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hi := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
      (hcont.intervalIntegrable (μ := volume) 0 1)
      ((continuous_const (y := |v.1| + |v.2.1| + 2 * |v.2.2|)).intervalIntegrable (μ := volume) 0 1) hpt
    simpa using hi
  exact le_trans hle_len hlen_bd

/-- `y`-circle projection is 1-Lipschitz with respect to `t3Dist M`:
`distS1 p.2.1 q.2.1 ≤ t3Dist M p q`. -/
lemma distS1_le_t3Dist (M : WarpedMetric) (p q : T3Point) :
    distS1 p.2.1 q.2.1 ≤ t3Dist M p q := by
  let S : Set ℝ := {L : ℝ | ∃ (γ : ℝ → T3Point) (k : ℤ × ℤ × ℤ),
    IsC1Curve γ ∧ γ 0 = p ∧ γ 1 = t3Shift q k ∧ L = curveLength M γ}
  have hS_ne : S.Nonempty := by
    let v : T3Point := (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2)
    let η : ℝ → T3Point := fun s => (p.1 + s * v.1, p.2.1 + s * v.2.1, p.2.2 + s * v.2.2)
    have hη_d : ∀ s : ℝ, HasDerivAt η v s := fun s =>
      let h1 : HasDerivAt (fun r => p.1 + r * v.1) v.1 s :=
        (((hasDerivAt_id' s).mul_const v.1).const_add p.1).congr_deriv (by ring)
      let h2 : HasDerivAt (fun r => p.2.1 + r * v.2.1) v.2.1 s :=
        (((hasDerivAt_id' s).mul_const v.2.1).const_add p.2.1).congr_deriv (by ring)
      let h3 : HasDerivAt (fun r => p.2.2 + r * v.2.2) v.2.2 s :=
        (((hasDerivAt_id' s).mul_const v.2.2).const_add p.2.2).congr_deriv (by ring)
      h1.prodMk (h2.prodMk h3)
    have hη_deriv : deriv η = fun _ => v := funext fun s => (hη_d s).deriv
    exact ⟨curveLength M η, η, (0, 0, 0),
      ⟨fun s _ => hη_deriv ▸ hη_d s, hη_deriv ▸ continuousOn_const⟩,
      by simp [η], by simp [η, v, t3Shift], rfl⟩
  refine le_csInf hS_ne ?_
  rintro L ⟨γ, k, hγ, hγ0, hγ1, rfl⟩
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := fun s hs =>
    (hγ.1 s hs).continuousAt.continuousWithinAt
  have hgn_cont : ContinuousOn (fun s => gNorm M (γ s) (deriv γ s)) (Set.Icc (0 : ℝ) 1) := by
    have ha : ContinuousOn (fun s => M.warp ((γ s).1, (γ s).2.1)) (Set.Icc (0 : ℝ) 1) :=
      M.smooth.continuous.continuousOn.comp
        ((continuous_fst.continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)).prodMk
          ((continuous_fst.comp continuous_snd).continuousOn.comp hγ_cont (fun _ _ => Set.mem_univ _)))
        (fun _ _ => Set.mem_univ _)
    have hsq : ContinuousOn (fun s => gNormSq M (γ s) (deriv γ s)) (Set.Icc (0 : ℝ) 1) :=
      (((continuous_fst.continuousOn.comp hγ.2 (fun _ _ => Set.mem_univ _)).pow 2).add
        (((continuous_fst.comp continuous_snd).continuousOn.comp hγ.2 (fun _ _ => Set.mem_univ _)).pow 2)).add
        ((ha.pow 2).mul (((continuous_snd.comp continuous_snd).continuousOn.comp hγ.2 (fun _ _ => Set.mem_univ _)).pow 2))
    exact Real.continuous_sqrt.continuousOn.comp hsq (fun _ _ => Set.mem_univ _)
  have hint : ∫ s in (0 : ℝ)..1, (deriv γ s).2.1 = q.2.1 + 2 * Real.pi * (k.2.1 : ℝ) - p.2.1 := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => (γ t).2.1) (deriv γ s).2.1 s := fun s hs =>
      (hγ.1 s (by rwa [Set.uIcc_of_le zero_le_one] at hs)).snd.fst
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_fst.comp continuous_snd).continuousOn.comp hγ.2 (fun _ _ => Set.mem_univ _)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)]
    simp [hγ0, hγ1, t3Shift]
  have hge : |q.2.1 + 2 * Real.pi * (k.2.1 : ℝ) - p.2.1| ≤ curveLength M γ := by
    rw [← hint]
    calc |∫ s in (0 : ℝ)..1, (deriv γ s).2.1|
        = ‖∫ s in (0 : ℝ)..1, (deriv γ s).2.1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..1, ‖(deriv γ s).2.1‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ curveLength M γ := by
          unfold curveLength
          refine intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            (((continuous_fst.comp continuous_snd).continuousOn.comp hγ.2 (fun _ _ => Set.mem_univ _)).norm.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
            (hgn_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one) fun s _ => ?_
          rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by unfold gNormSq; nlinarith [sq_nonneg (deriv γ s).1, sq_nonneg (M.warp ((γ s).1, (γ s).2.1) * (deriv γ s).2.2)])
  have hd_le : distS1 p.2.1 q.2.1 ≤ |q.2.1 + 2 * Real.pi * (k.2.1 : ℝ) - p.2.1| := by
    have h := abs_wrapPi_le_sub_int (p.2.1 - q.2.1) k.2.1
    have hrew : (p.2.1 - q.2.1) - 2 * Real.pi * (k.2.1 : ℝ) =
        -(q.2.1 + 2 * Real.pi * (k.2.1 : ℝ) - p.2.1) := by ring
    rw [hrew, abs_neg] at h
    exact h
  exact le_trans hd_le hge

/-- Deck-periodicity of `IsT3Loop` for integer shifts `n : ℤ`. -/
lemma isT3Loop_add_int {α : ℝ → T3Point} {k : ℤ × ℤ × ℤ}
    (hper : ∀ s : ℝ, α (s + 1) = t3Shift (α s) k) (s : ℝ) (n : ℤ) :
    α (s + (n : ℝ)) = t3Shift (α s) (n * k.1, n * k.2.1, n * k.2.2) := by
  refine Int.induction_on n (by simp [t3Shift]) (fun m ih => ?_) (fun m ih => ?_)
  · have h1 : s + (((m : ℤ) + 1 : ℤ) : ℝ) = (s + ((m : ℤ) : ℝ)) + 1 := by push_cast; ring
    rw [h1, hper, ih, t3Shift_add]
    congr 1; ext <;> ring
  · have h1 : s + ((-↑m - 1 : ℤ) : ℝ) + 1 = s + ((-↑m : ℤ) : ℝ) := by push_cast; ring
    have h2 := hper (s + ((-↑m - 1 : ℤ) : ℝ))
    rw [h1, ih] at h2
    -- Cancel `t3Shift _ k` from both sides.
    unfold t3Shift at h2 ⊢
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · push_cast at e1 ⊢
      linarith [show 2 * Real.pi * ((-(m : ℝ) - 1) * (k.1 : ℝ)) =
        2 * Real.pi * (-(m : ℝ) * (k.1 : ℝ)) - 2 * Real.pi * (k.1 : ℝ) by ring]
    · push_cast at e2 ⊢
      linarith [show 2 * Real.pi * ((-(m : ℝ) - 1) * (k.2.1 : ℝ)) =
        2 * Real.pi * (-(m : ℝ) * (k.2.1 : ℝ)) - 2 * Real.pi * (k.2.1 : ℝ) by ring]
    · push_cast at e3 ⊢
      linarith [show 2 * Real.pi * ((-(m : ℝ) - 1) * (k.2.2 : ℝ)) =
        2 * Real.pi * (-(m : ℝ) * (k.2.2 : ℝ)) - 2 * Real.pi * (k.2.2 : ℝ) by ring]

/-! ## Piecewise Constant Speed of `pursuitLoop` -/

/-- For any cyclic geodesic pursuit `(agent, seg)` on `(T³, M)` and any time `t ≥ 0`:
(1) at each parameter joint `j / N`, `pursuitLoop N hN seg t` equals `agent j t`, and
`seg j t 1` equals the next agent `agent ((j + 1) mod N) t` up to a lattice shift `t3Shift`;
(2) on each open piece `(j / N, (j + 1) / N)`, `pursuitLoop N hN seg t` has derivative
`(N : ℝ) • deriv (seg j t) ((N : ℝ) * s - j)` and speed `gNorm` equal to
`N * curveLength M (seg j t)`;
(3) if all segment lengths `curveLength M (seg i t)` are equal at time `t`, then that speed
equals `∑ i : Fin N, curveLength M (seg i t)` on every piece. -/
theorem pursuitLoop_piecewise_constant_speed
    (M : WarpedMetric) (N : ℕ) (hN : 0 < N)
    (agent : Fin N → ℝ → T3Point) (seg : Fin N → ℝ → ℝ → T3Point)
    (hpursuit : IsCyclicPursuit M N hN agent seg)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ j : Fin N,
      pursuitLoop N hN seg t ((j.1 : ℝ) / (N : ℝ)) = agent j t ∧
      ∃ k₀ : ℤ × ℤ × ℤ,
        seg j t 1 = t3Shift (agent ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩ t) k₀) ∧
    (∀ (j : Fin N) (s : ℝ),
      (j.1 : ℝ) / (N : ℝ) < s → s < ((j.1 : ℝ) + 1) / (N : ℝ) →
      HasDerivAt (pursuitLoop N hN seg t)
        ((N : ℝ) • deriv (seg j t) ((N : ℝ) * s - (j.1 : ℝ))) s ∧
      gNorm M (pursuitLoop N hN seg t s) (deriv (pursuitLoop N hN seg t) s) =
        (N : ℝ) * curveLength M (seg j t)) ∧
    ((∀ i j : Fin N, curveLength M (seg i t) = curveLength M (seg j t)) →
      ∀ (j : Fin N) (s : ℝ),
        (j.1 : ℝ) / (N : ℝ) < s → s < ((j.1 : ℝ) + 1) / (N : ℝ) →
        gNorm M (pursuitLoop N hN seg t s) (deriv (pursuitLoop N hN seg t) s) =
          ∑ i : Fin N, curveLength M (seg i t)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hseg_geo : ∀ j : Fin N,
      IsShortestGeodesic M (agent j t)
        (agent ⟨(j.1 + 1) % N, Nat.mod_lt _ hN⟩ t) (seg j t) :=
    fun j => (hpursuit.2.1 j t ht).1
  have hloop_piece : ∀ (j : Fin N) (u : ℝ),
      (j.1 : ℝ) / (N : ℝ) ≤ u → u < ((j.1 : ℝ) + 1) / (N : ℝ) →
      pursuitLoop N hN seg t u = seg j t ((N : ℝ) * u - (j.1 : ℝ)) := by
    intro j u hu_lo hu_hi
    have hj_lt : j.1 < N := j.2
    have hu_nn : 0 ≤ u :=
      le_trans (div_nonneg (Nat.cast_nonneg j.1) hN_pos.le) hu_lo
    have hj1_nat : j.1 + 1 ≤ N := hj_lt
    have hj1_le : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj1_nat
    have hu_lt1 : u < 1 :=
      lt_of_lt_of_le hu_hi ((div_le_one hN_pos).mpr hj1_le)
    have hfl_u : Int.floor u = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using hu_nn, by simpa using hu_lt1⟩
    have hu₀ : u - (Int.floor u : ℝ) = u := by
      rw [hfl_u, Int.cast_zero, sub_zero]
    have hNu_lo : (j.1 : ℝ) ≤ (N : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left hu_lo hN_pos.le
      rwa [mul_div_cancel₀ _ hN_ne] at h1
    have hNu_hi : (N : ℝ) * u < (j.1 : ℝ) + 1 := by
      have h1 := mul_lt_mul_of_pos_left hu_hi hN_pos
      rwa [mul_div_cancel₀ _ hN_ne] at h1
    have hfl_Nu : Nat.floor ((N : ℝ) * u) = j.1 := by
      have hm_le : (Nat.floor ((N : ℝ) * u) : ℝ) ≤ (N : ℝ) * u :=
        Nat.floor_le (mul_nonneg hN_pos.le hu_nn)
      have hm_lt : (N : ℝ) * u < (Nat.floor ((N : ℝ) * u) : ℝ) + 1 :=
        Nat.lt_floor_add_one ((N : ℝ) * u)
      have h1 : (Nat.floor ((N : ℝ) * u) : ℝ) < (j.1 : ℝ) + 1 := by linarith
      have h2 : (j.1 : ℝ) < (Nat.floor ((N : ℝ) * u) : ℝ) + 1 := by linarith
      have h1' : Nat.floor ((N : ℝ) * u) < j.1 + 1 := by exact_mod_cast h1
      have h2' : j.1 < Nat.floor ((N : ℝ) * u) + 1 := by exact_mod_cast h2
      omega
    have hjNat :
        min (N - 1) (Nat.floor ((N : ℝ) * (u - (Int.floor u : ℝ)))) = j.1 := by
      rw [hu₀, hfl_Nu]
      exact min_eq_right (by omega)
    have harg : (N : ℝ) * (u - (Int.floor u : ℝ)) -
        ((min (N - 1) (Nat.floor ((N : ℝ) * (u - (Int.floor u : ℝ)))) : ℕ) : ℝ) =
        (N : ℝ) * u - (j.1 : ℝ) := by
      rw [hjNat, hu₀]
    unfold pursuitLoop
    dsimp only
    rw [harg]
    refine congrArg (fun i : Fin N => seg i t ((N : ℝ) * u - (j.1 : ℝ))) ?_
    exact Fin.ext hjNat
  have hspeed : ∀ (j : Fin N) (s : ℝ),
      (j.1 : ℝ) / (N : ℝ) < s → s < ((j.1 : ℝ) + 1) / (N : ℝ) →
      HasDerivAt (pursuitLoop N hN seg t)
        ((N : ℝ) • deriv (seg j t) ((N : ℝ) * s - (j.1 : ℝ))) s ∧
      gNorm M (pursuitLoop N hN seg t s) (deriv (pursuitLoop N hN seg t) s) =
        (N : ℝ) * curveLength M (seg j t) := by
    intro j s hs_lo hs_hi
    obtain ⟨hC1, _, _, hcs, _⟩ := hseg_geo j
    let τ : ℝ := (N : ℝ) * s - (j.1 : ℝ)
    have hτ_lo : 0 < τ := by
      have h1 := mul_lt_mul_of_pos_left hs_lo hN_pos
      rw [mul_div_cancel₀ _ hN_ne] at h1
      dsimp only [τ]; linarith
    have hτ_hi : τ < 1 := by
      have h1 := mul_lt_mul_of_pos_left hs_hi hN_pos
      rw [mul_div_cancel₀ _ hN_ne] at h1
      dsimp only [τ]; linarith
    have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ_lo.le, hτ_hi.le⟩
    have haff : HasDerivAt (fun u : ℝ => (N : ℝ) * u - (j.1 : ℝ)) (N : ℝ) s := by
      have h1 : HasDerivAt (fun u : ℝ => (N : ℝ) * u) ((N : ℝ) * 1) s :=
        (hasDerivAt_id s).const_mul (N : ℝ)
      have h2 : HasDerivAt (fun u : ℝ => (N : ℝ) * u - (j.1 : ℝ)) ((N : ℝ) * 1 - 0) s :=
        h1.sub (hasDerivAt_const s (j.1 : ℝ))
      exact h2.congr_deriv (by ring)
    have hcomp : HasDerivAt (fun u : ℝ => seg j t ((N : ℝ) * u - (j.1 : ℝ)))
        ((N : ℝ) • deriv (seg j t) τ) s :=
      (hC1.1 τ hτ_mem).scomp s haff
    have hev : pursuitLoop N hN seg t =ᶠ[𝓝 s]
        (fun u : ℝ => seg j t ((N : ℝ) * u - (j.1 : ℝ))) :=
      Filter.mem_of_superset (Ioo_mem_nhds hs_lo hs_hi) fun u hu =>
        hloop_piece j u hu.1.le hu.2
    have hderiv : HasDerivAt (pursuitLoop N hN seg t)
        ((N : ℝ) • deriv (seg j t) τ) s :=
      hcomp.congr_of_eventuallyEq hev
    refine ⟨hderiv, ?_⟩
    rw [hderiv.deriv, hloop_piece j s hs_lo.le hs_hi]
    change gNorm M (seg j t τ) ((N : ℝ) • deriv (seg j t) τ) =
      (N : ℝ) * curveLength M (seg j t)
    have hscale : gNormSq M (seg j t τ) ((N : ℝ) • deriv (seg j t) τ) =
        (N : ℝ) ^ 2 * gNormSq M (seg j t τ) (deriv (seg j t) τ) := by
      unfold gNormSq
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    unfold gNorm
    rw [hscale, Real.sqrt_mul (sq_nonneg (N : ℝ)), Real.sqrt_sq hN_pos.le]
    change (N : ℝ) * gNorm M (seg j t τ) (deriv (seg j t) τ) =
      (N : ℝ) * curveLength M (seg j t)
    rw [hcs τ hτ_mem]
  refine ⟨?_, hspeed, ?_⟩
  · intro j
    obtain ⟨_, hstart, hend, _, _⟩ := hseg_geo j
    refine ⟨?_, hend⟩
    have hlt : (j.1 : ℝ) / (N : ℝ) < ((j.1 : ℝ) + 1) / (N : ℝ) := by
      rw [add_div]
      linarith [div_pos (zero_lt_one : (0 : ℝ) < 1) hN_pos]
    rw [hloop_piece j ((j.1 : ℝ) / (N : ℝ)) le_rfl hlt]
    have h0 : (N : ℝ) * ((j.1 : ℝ) / (N : ℝ)) - (j.1 : ℝ) = 0 := by
      rw [mul_div_cancel₀ _ hN_ne, sub_self]
    rw [h0, hstart]
  · intro heq j s hs_lo hs_hi
    rw [(hspeed j s hs_lo hs_hi).2]
    have hsum : ∑ i : Fin N, curveLength M (seg i t) =
        (N : ℝ) * curveLength M (seg j t) := by
      calc ∑ i : Fin N, curveLength M (seg i t)
          = ∑ _i : Fin N, curveLength M (seg j t) :=
            Finset.sum_congr rfl fun i _ => heq i j
        _ = (N : ℝ) * curveLength M (seg j t) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]

/-! ## Refutation of Gekhtman's Conjecture 4.1 (`refutation_gekhtman_conjecture_4_1`) -/

set_option maxHeartbeats 800000 in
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
  obtain ⟨M, hM, hM_bounds, hM_local, hM_closed⟩ := gekhtman_metric_smooth_and_ge_one
  obtain ⟨W⟩ := build_pursuit_orbit M hM
  have hNpos : 0 < W.N := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) W.hN3
  let h : ℝ := 2 * Real.pi / (W.N : ℝ)
  let agent : Fin W.N → ℝ → T3Point := fun i t => (W.x t, W.y t, W.z t + (i.1 : ℝ) * h)
  -- Subsequential convergence helper (reused both for conjunct 4 and for conjunct 5).
  have hsubseq : ∀ yStar : ℝ, ∃ (seq : ℕ → ℝ) (zStar : ℝ),
      Filter.Tendsto seq Filter.atTop Filter.atTop ∧
      IsClosedGeodesic M (fun s => (0, yStar, zStar + 2 * Real.pi * s)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ s ∈ Set.Icc (0 : ℝ) 1,
        t3Dist M (pursuitLoop W.N hNpos W.seg (seq k) s)
          (0, yStar, zStar + 2 * Real.pi * s) < ε := by
    intro yStar
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    -- Pick times `t_k ≥ 0` with `W.y (t_k) = yStar + 2π * m_k` and `t_k ≥ 2π * k`.
    let m0 : ℤ := Int.ceil ((W.y 0 - yStar) / (2 * Real.pi)) + 1
    let mSeq : ℕ → ℤ := fun k => m0 + (k : ℤ)
    have htarget_gt : ∀ k : ℕ, W.y 0 + 2 * Real.pi * (k : ℝ) ≤ yStar + 2 * Real.pi * (mSeq k : ℝ) := by
      intro k
      have hceil : (W.y 0 - yStar) / (2 * Real.pi) ≤ (Int.ceil ((W.y 0 - yStar) / (2 * Real.pi)) : ℝ) :=
        Int.le_ceil _
      have h1 : W.y 0 - yStar ≤ 2 * Real.pi * (Int.ceil ((W.y 0 - yStar) / (2 * Real.pi)) : ℝ) :=
        (div_le_iff₀ h2pi_pos).mp hceil |> fun h' => by linarith
      dsimp only [mSeq, m0]
      push_cast
      linarith
    have htk_exists : ∀ k : ℕ, ∃ t : ℝ, 0 ≤ t ∧ W.y t = yStar + 2 * Real.pi * (mSeq k : ℝ) := by
      intro k
      have htop := (Filter.tendsto_atTop_atTop.mp W.hy_top) (yStar + 2 * Real.pi * (mSeq k : ℝ))
      obtain ⟨T, hT⟩ := htop
      let T' : ℝ := max 0 T
      have hT'0 : 0 ≤ T' := le_max_left _ _
      have hy0_le : W.y 0 ≤ yStar + 2 * Real.pi * (mSeq k : ℝ) := by
        have := htarget_gt k
        have : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
        linarith
      have hyT'_ge : yStar + 2 * Real.pi * (mSeq k : ℝ) ≤ W.y T' := hT T' (le_max_right _ _)
      obtain ⟨t, ht, hyt⟩ := intermediate_value_Icc hT'0
        (W.hy_cont.mono fun s hs => hs.1) ⟨hy0_le, hyT'_ge⟩
      exact ⟨t, ht.1, hyt⟩
    choose tSeq htSeq_nn htSeq_y using htk_exists
    -- Reduce `W.z (tSeq k)` modulo `2π` into the compact interval `[0, 2π]` and extract a convergent subsequence.
    let qSeq : ℕ → ℤ := fun k => Int.floor (W.z (tSeq k) / (2 * Real.pi))
    let wSeq : ℕ → ℝ := fun k => W.z (tSeq k) - 2 * Real.pi * (qSeq k : ℝ)
    have hw_mem : ∀ k : ℕ, wSeq k ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      intro k
      have hfl := Int.floor_le (W.z (tSeq k) / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (W.z (tSeq k) / (2 * Real.pi))
      have hmul : 2 * Real.pi * (W.z (tSeq k) / (2 * Real.pi)) = W.z (tSeq k) :=
        mul_div_cancel₀ _ h2pi_pos.ne'
      dsimp only [wSeq, qSeq]
      constructor
      · have := mul_le_mul_of_nonneg_left hfl h2pi_pos.le; linarith
      · have := mul_lt_mul_of_pos_left hlt h2pi_pos; linarith
    obtain ⟨zStar, _, φ, hφ_strict, hφ_tend⟩ := isCompact_Icc.tendsto_subseq hw_mem
    let seq : ℕ → ℝ := fun k => tSeq (φ k)
    have hseq_ge : ∀ k : ℕ, 2 * Real.pi * (k : ℝ) ≤ seq k := by
      intro k
      have hφk : k ≤ φ k := hφ_strict.id_le k
      have hφkR : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφk
      have hlin := W.hy_le_lin (seq k) (htSeq_nn (φ k))
      have hgt := htarget_gt (φ k)
      have hy_eq := htSeq_y (φ k)
      change W.y (seq k) = yStar + 2 * Real.pi * (mSeq (φ k) : ℝ) at hy_eq
      nlinarith [Real.pi_pos]
    have hseq_top : Filter.Tendsto seq Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨Nat.ceil (max 0 M / (2 * Real.pi)), fun k hk => ?_⟩
      have h1 : max 0 M / (2 * Real.pi) ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast hk)
      have h2 : max 0 M ≤ 2 * Real.pi * (k : ℝ) := by
        have := (div_le_iff₀ h2pi_pos).mp h1; linarith
      exact le_trans (le_max_right 0 M) (le_trans h2 (hseq_ge k))
    refine ⟨seq, zStar, hseq_top, hM_closed yStar zStar, fun ε hε => ?_⟩
    -- Uniform distance bound on `pursuitLoop` as `x (seq k) → 0⁺` and `wSeq (φ k) → zStar`.
    have hx_seq_zero : Filter.Tendsto (fun k => W.x (seq k)) Filter.atTop (nhds 0) :=
      W.hx_zero.comp hseq_top
    -- Choose `δ₁ > 0` small enough that for `0 < xx < δ₁`,
    -- `R(xx) := (3/2) h² exp(-1/xx) / xx² ≤ min (xx / 2) (ε / 16)` and
    -- `eta(xx) := 2 exp(-1 / (2 xx)) ≤ min 1 (ε / (128 * h))`.
    have htend_x2 : Tendsto (fun xx : ℝ => (1 / xx) ^ 2 * Real.exp (-1 / xx)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Polynomial.eval x⁻¹ (Polynomial.X ^ 2 : Polynomial ℝ) * expNegInvGlue x)
          (𝓝[>] 0) (𝓝 0) :=
        (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ 2 : Polynomial ℝ)).mono_left
          nhdsWithin_le_nhds
      refine h1.congr' (mem_of_superset self_mem_nhdsWithin fun xx hxx => ?_)
      have hxx0 : 0 < xx := hxx
      change Polynomial.eval xx⁻¹ (Polynomial.X ^ 2 : Polynomial ℝ) * expNegInvGlue xx =
        (1 / xx) ^ 2 * Real.exp (-1 / xx)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, expNegInvGlue, not_le.mpr hxx0, ↓reduceIte,
        one_div]
      rw [neg_div, one_div]
    have htend_x3 : Tendsto (fun xx : ℝ => (1 / xx) ^ 3 * Real.exp (-1 / xx)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Polynomial.eval x⁻¹ (Polynomial.X ^ 3 : Polynomial ℝ) * expNegInvGlue x)
          (𝓝[>] 0) (𝓝 0) :=
        (expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X ^ 3 : Polynomial ℝ)).mono_left
          nhdsWithin_le_nhds
      refine h1.congr' (mem_of_superset self_mem_nhdsWithin fun xx hxx => ?_)
      have hxx0 : 0 < xx := hxx
      change Polynomial.eval xx⁻¹ (Polynomial.X ^ 3 : Polynomial ℝ) * expNegInvGlue xx =
        (1 / xx) ^ 3 * Real.exp (-1 / xx)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, expNegInvGlue, not_le.mpr hxx0, ↓reduceIte,
        one_div]
      rw [neg_div, one_div]
    have htend_e2 : Tendsto (fun xx : ℝ => Real.exp (-1 / (2 * xx))) (𝓝[>] 0) (𝓝 0) := by
      have h1 := expNegInvGlue.tendsto_polynomial_inv_mul_zero (1 : Polynomial ℝ)
      have hmul : Tendsto (fun xx : ℝ => 2 * xx) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun xx : ℝ => (2 : ℝ) * xx) := continuous_const.mul continuous_id
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcomp := h1.comp hmul
      refine hcomp.congr' (mem_of_superset self_mem_nhdsWithin fun xx hxx => ?_)
      have hxx0 : 0 < xx := hxx
      change Polynomial.eval (2 * xx)⁻¹ (1 : Polynomial ℝ) * expNegInvGlue (2 * xx) =
        Real.exp (-1 / (2 * xx))
      simp only [Polynomial.eval_one, one_mul, expNegInvGlue,
        not_le.mpr (by linarith : 0 < 2 * xx), ↓reduceIte]
      congr 1; ring
    have hev1 := htend_x2.eventually (gt_mem_nhds (by positivity : 0 < ε / (24 * h ^ 2)))
    have hev2 := htend_x3.eventually (gt_mem_nhds (by positivity : 0 < 1 / (3 * h ^ 2)))
    have hev3 := htend_e2.eventually (gt_mem_nhds (lt_min (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : 0 < ε / (256 * h))))
    have hev_all := Filter.inter_mem hev1 (Filter.inter_mem hev2 hev3)
    rw [Metric.mem_nhdsWithin_iff] at hev_all
    obtain ⟨δ₀, hδ₀_pos, hδ₀_prop⟩ := hev_all
    let δ₁ : ℝ := min (1 / 8) (min (ε / 8) δ₀)
    have hδ₁_pos : 0 < δ₁ := lt_min (by norm_num) (lt_min (by positivity) hδ₀_pos)
    obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp hx_seq_zero) δ₁ hδ₁_pos
    obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hφ_tend) (ε / 8) (by positivity)
    refine ⟨max K₁ K₂, fun k hk s hs => ?_⟩
    have hk1 : K₁ ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : K₂ ≤ k := le_trans (le_max_right _ _) hk
    have hxk_pos : 0 < W.x (seq k) := W.hx_pos (seq k) (htSeq_nn (φ k))
    have hxk_lt : W.x (seq k) < δ₁ := by
      have h1 := hK₁ k hk1
      rwa [Real.dist_eq, sub_zero, abs_of_pos hxk_pos] at h1
    have hwk_close : |wSeq (φ k) - zStar| < ε / 8 := by
      have h1 := hK₂ k hk2
      simpa [Function.comp, Real.dist_eq] using h1
    have hxk_18 : W.x (seq k) < 1 / 8 := lt_of_lt_of_le hxk_lt (min_le_left _ _)
    have hxk_eps8 : W.x (seq k) < ε / 8 := lt_of_lt_of_le hxk_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have hxk_ball : W.x (seq k) ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hxk_pos]
      exact lt_of_lt_of_le hxk_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    obtain ⟨hbd_x2, hbd_x3, hbd_e2⟩ := hδ₀_prop ⟨hxk_ball, hxk_pos⟩
    -- Bound the BVP displacement `u_k` and fiber speed deviation at time `seq k`.
    let b_k : BasePoint := (W.x (seq k), W.y (seq k))
    let u_k : LoopSpace := bvpFixed W.B W.hh_pos.le W.hsmall b_k
    have hR_le : dist (0 : LoopSpace) u_k ≤ (3 / 2 : ℝ) * h ^ 2 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 := by
      have h1 := norm_bvpFixed_le W.B W.hh_pos.le W.hsmall b_k
      rw [W.hA2] at h1
      have hg := abs_baseGrad_gekhtmanWarp_small (y := b_k.2) hxk_pos (by linarith : b_k.1 < 1 / 2)
      have hG : max |(baseGrad M.warp b_k).1| |(baseGrad M.warp b_k).2| ≤
          3 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 := by
        rw [hM]
        have hx2_le1 : b_k.1 ^ 2 ≤ 1 := by nlinarith
        have hE_le : Real.exp (-1 / b_k.1) ≤ 3 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 := by
          have hdiv : Real.exp (-1 / b_k.1) / 1 ≤ 3 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 :=
            div_le_div₀ (by positivity) (by linarith [Real.exp_pos (-1 / b_k.1)])
              (sq_pos_of_pos hxk_pos) hx2_le1
          simpa using hdiv
        exact max_le hg.1 (le_trans hg.2 hE_le)
      have hm := mul_le_mul_of_nonneg_left hG (by positivity : 0 ≤ (1 / 4 : ℝ) * h ^ 2 * 2)
      have hrew : (1 / 4 : ℝ) * h ^ 2 * 2 * (3 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2) =
          (3 / 2 : ℝ) * h ^ 2 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 := by ring
      linarith only [h1, hm, hrew]
    have hh_pos' : 0 < h := W.hh_pos
    have hh_ne : h ≠ 0 := hh_pos'.ne'
    have hR_eps : dist (0 : LoopSpace) u_k ≤ ε / 16 := by
      have h1 : (3 / 2 : ℝ) * h ^ 2 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 =
          (3 / 2 : ℝ) * h ^ 2 * ((1 / b_k.1) ^ 2 * Real.exp (-1 / b_k.1)) := by
        rw [div_pow (1 : ℝ) b_k.1 2, one_pow]; ring
      have h2 : (3 / 2 : ℝ) * h ^ 2 * ((1 / b_k.1) ^ 2 * Real.exp (-1 / b_k.1)) <
          (3 / 2 : ℝ) * h ^ 2 * (ε / (24 * h ^ 2)) :=
        mul_lt_mul_of_pos_left hbd_x2 (by positivity)
      have h3 : (3 / 2 : ℝ) * h ^ 2 * (ε / (24 * h ^ 2)) = ε / 16 := by
        rw [show (3 / 2 : ℝ) * h ^ 2 * (ε / (24 * h ^ 2)) = (h ^ 2 / h ^ 2) * (ε / 16) by ring,
          div_self (pow_ne_zero 2 hh_ne), one_mul]
      linarith
    have hR_half_x : dist (0 : LoopSpace) u_k ≤ b_k.1 / 2 := by
      have h1 : (3 / 2 : ℝ) * h ^ 2 * Real.exp (-1 / b_k.1) / b_k.1 ^ 2 =
          b_k.1 * ((3 / 2 : ℝ) * h ^ 2 * ((1 / b_k.1) ^ 3 * Real.exp (-1 / b_k.1))) := by
        field_simp [hxk_pos.ne'] <;> ring
      have h2 : (3 / 2 : ℝ) * h ^ 2 * ((1 / b_k.1) ^ 3 * Real.exp (-1 / b_k.1)) <
          (3 / 2 : ℝ) * h ^ 2 * (1 / (3 * h ^ 2)) :=
        mul_lt_mul_of_pos_left hbd_x3 (by positivity)
      have h3 : (3 / 2 : ℝ) * h ^ 2 * (1 / (3 * h ^ 2)) = 1 / 2 := by
        rw [show (3 / 2 : ℝ) * h ^ 2 * (1 / (3 * h ^ 2)) = (h ^ 2 / h ^ 2) * (1 / 2) by ring,
          div_self (pow_ne_zero 2 hh_ne), one_mul]
      nlinarith
    -- Case split: `s = 1` vs `s ∈ [0, 1)`.
    by_cases hs1 : s = 1
    · subst hs1
      have hloop1 : pursuitLoop W.N hNpos W.seg (seq k) 1 = (b_k.1, b_k.2, W.z (seq k)) := by
        unfold pursuitLoop
        simp only [Int.floor_one, Int.cast_one, sub_self, mul_zero, Nat.floor_zero, min_eq_right (Nat.zero_le _),
          Nat.cast_zero, W.hseg_eq, zero_mul, add_zero]
        exact (geoCurve_endpoints W.B W.hh_pos.le W.hsmall b_k (W.z (seq k))).1
      rw [hloop1]
      have hd := t3Dist_le_of_t3Shift (fun b => (hM_bounds b).2)
        (b_k.1, b_k.2, W.z (seq k)) (0, yStar, zStar + 2 * Real.pi * 1) (0, mSeq (φ k), qSeq (φ k) - 1)
      have hy_eq : yStar + 2 * Real.pi * (mSeq (φ k) : ℝ) = b_k.2 := (htSeq_y (φ k)).symm
      have hz_eq : (zStar + 2 * Real.pi * 1 + 2 * Real.pi * ((qSeq (φ k) - 1 : ℤ) : ℝ)) - W.z (seq k) =
          -(wSeq (φ k) - zStar) := by
        dsimp only [wSeq, seq]; push_cast; ring
      simp only [t3Shift, Int.cast_zero, mul_zero, add_zero, zero_sub, abs_neg, hy_eq, sub_self,
        abs_zero, hz_eq] at hd
      rw [abs_of_pos hxk_pos] at hd
      linarith
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      have hfl_s : Int.floor s = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs.1, by simpa using hs_lt1⟩
      let jNat : ℕ := Nat.floor ((W.N : ℝ) * s)
      have hj_lt : jNat < W.N := by
        have h1 : (W.N : ℝ) * s < (W.N : ℝ) := by
          have hN_posR : (0 : ℝ) < (W.N : ℝ) := by positivity
          nlinarith
        exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hs.1)).mpr h1
      have hj_min : min (W.N - 1) jNat = jNat := min_eq_right (by omega)
      let τ : ℝ := (W.N : ℝ) * s - (jNat : ℝ)
      have hτ_mem : τ ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [τ, jNat]
        exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hs.1)),
          by linarith [Nat.lt_floor_add_one ((W.N : ℝ) * s)]⟩
      have hloop_eq : pursuitLoop W.N hNpos W.seg (seq k) s =
          geoCurve W.B W.hh_pos.le W.hsmall b_k (W.z (seq k) + (jNat : ℝ) * h) τ := by
        unfold pursuitLoop
        have hm : min (W.N - 1) (Nat.floor ((W.N : ℝ) * s)) = jNat := hj_min
        simp only [hfl_s, Int.cast_zero, sub_zero, W.hseg_eq]
        rw [hm]
      rw [hloop_eq]
      -- Bound the three coordinate errors against `t3Shift (0, yStar, zStar + 2π s) (0, mSeq (φ k), qSeq (φ k))`.
      let p_loop := geoCurve W.B W.hh_pos.le W.hsmall b_k (W.z (seq k) + (jNat : ℝ) * h) τ
      have hbase_eq := geoCurve_base_eq_evalPath W.B W.hh_pos.le W.hsmall b_k (W.z (seq k) + (jNat : ℝ) * h) hτ_mem
      have hu_pt : |(u_k (clamp01 τ)).1| ≤ dist (0 : LoopSpace) u_k ∧
          |(u_k (clamp01 τ)).2| ≤ dist (0 : LoopSpace) u_k := by
        have hle : dist (0 : BasePoint) (u_k (clamp01 τ)) ≤ dist (0 : LoopSpace) u_k :=
          ContinuousMap.dist_apply_le_dist (f := (0 : LoopSpace)) (g := u_k) (clamp01 τ)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
          zero_sub, zero_sub, abs_neg, abs_neg] at hle
        exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
      have hx_err : |0 - p_loop.1| ≤ b_k.1 + dist (0 : LoopSpace) u_k := by
        have hp1 : p_loop.1 = b_k.1 + (u_k (clamp01 τ)).1 := congrArg Prod.fst hbase_eq
        rw [zero_sub, abs_neg, hp1]
        have htri := abs_add_le b_k.1 (u_k (clamp01 τ)).1
        rw [abs_of_pos hxk_pos] at htri
        linarith [hu_pt.1]
      have hy_err : |(yStar + 2 * Real.pi * (mSeq (φ k) : ℝ)) - p_loop.2.1| ≤ dist (0 : LoopSpace) u_k := by
        have hp2 : p_loop.2.1 = b_k.2 + (u_k (clamp01 τ)).2 := congrArg Prod.snd hbase_eq
        have hy_eq : yStar + 2 * Real.pi * (mSeq (φ k) : ℝ) = b_k.2 := (htSeq_y (φ k)).symm
        rw [hy_eq, hp2, show b_k.2 - (b_k.2 + (u_k (clamp01 τ)).2) = -(u_k (clamp01 τ)).2 by ring, abs_neg]
        exact hu_pt.2
      -- Bound the fiber-coordinate error `|∫₀^τ (J_k / a(r)² - h) dr| ≤ ε / 8`.
      let η_k : ℝ := 2 * Real.exp (-1 / (2 * b_k.1))
      have hη_le_one : η_k ≤ 1 := by
        have h1 : Real.exp (-1 / (2 * b_k.1)) < 1 / 2 := lt_of_lt_of_le hbd_e2 (min_le_left _ _)
        dsimp only [η_k]; linarith
      have hη_small : 16 * h * η_k < ε / 8 := by
        have h1 : Real.exp (-1 / (2 * b_k.1)) < ε / (256 * h) := lt_of_lt_of_le hbd_e2 (min_le_right _ _)
        dsimp only [η_k]
        have hmul := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 32 * h)
        have hrew : 32 * h * (ε / (256 * h)) = ε / 8 := by
          rw [show 32 * h * (ε / (256 * h)) = (h / h) * (ε / 8) by ring, div_self hh_ne, one_mul]
        linarith
      have ha_close_r : ∀ r ∈ Set.Icc (0 : ℝ) 1,
          1 ≤ M.warp (evalPath b_k u_k r) ∧ M.warp (evalPath b_k u_k r) ≤ 1 + η_k := by
        intro r _
        have hru : |(u_k (clamp01 r)).1| ≤ b_k.1 / 2 := by
          have hle : dist (0 : BasePoint) (u_k (clamp01 r)) ≤ dist (0 : LoopSpace) u_k :=
            ContinuousMap.dist_apply_le_dist (f := (0 : LoopSpace)) (g := u_k) (clamp01 r)
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
            zero_sub, zero_sub, abs_neg, abs_neg] at hle
          exact le_trans (le_trans (le_max_left _ _) hle) hR_half_x
        have hrx_pos : 0 < (evalPath b_k u_k r).1 := by
          change 0 < b_k.1 + (u_k (clamp01 r)).1; linarith [(abs_le.mp hru).1]
        have hrx_le : (evalPath b_k u_k r).1 ≤ 2 * b_k.1 := by
          change b_k.1 + (u_k (clamp01 r)).1 ≤ 2 * b_k.1; linarith [(abs_le.mp hru).2]
        have hrx_12 : (evalPath b_k u_k r).1 < 1 / 2 := by linarith
        refine ⟨(hM_bounds _).1, ?_⟩
        have hloc := hM_local (evalPath b_k u_k r).1 (evalPath b_k u_k r).2 hrx_pos hrx_12
        change M.warp ((evalPath b_k u_k r).1, (evalPath b_k u_k r).2) ≤ 1 + η_k
        rw [hloc]
        have hsin : Real.sin ((evalPath b_k u_k r).2 - 1 / (evalPath b_k u_k r).1) ≤ 1 :=
          Real.sin_le_one _
        have hexp_le : Real.exp (-1 / (evalPath b_k u_k r).1) ≤ Real.exp (-1 / (2 * b_k.1)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : 1 / (2 * b_k.1) ≤ 1 / (evalPath b_k u_k r).1 :=
            one_div_le_one_div_of_le hrx_pos hrx_le
          rw [neg_div, neg_div]
          linarith only [h1]
        dsimp only [η_k]
        nlinarith [Real.exp_pos (-1 / (evalPath b_k u_k r).1)]
      have hI_close : 1 / (1 + η_k) ^ 2 ≤ invA2Int M b_k u_k ∧ invA2Int M b_k u_k ≤ 1 := by
        have hc : Continuous (fun r => 1 / (M.warp (evalPath b_k u_k r)) ^ 2) :=
          continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b_k u_k)).pow 2)
            (fun r => pow_ne_zero 2 (M.pos _).ne')
        unfold invA2Int
        constructor
        · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            ((continuous_const (y := 1 / (1 + η_k) ^ 2)).intervalIntegrable (μ := volume) 0 1)
            (hc.intervalIntegrable (μ := volume) 0 1) fun r hr =>
              one_div_le_one_div_of_le (pow_pos (M.pos _) 2)
                (pow_le_pow_left₀ (M.pos _).le (ha_close_r r hr).2 2)
          simpa using h
        · have h := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (μ := volume) zero_le_one
            (hc.intervalIntegrable (μ := volume) 0 1)
            ((continuous_const (y := (1 : ℝ))).intervalIntegrable (μ := volume) 0 1) fun r hr => by
              have h1 : (1 : ℝ) ≤ (M.warp (evalPath b_k u_k r)) ^ 2 := by
                have := (ha_close_r r hr).1; nlinarith
              simpa using one_div_le_one_div_of_le zero_lt_one h1
          simpa using h
      have hJ_close : h ≤ angMom M h b_k u_k ∧ angMom M h b_k u_k ≤ h * (1 + η_k) ^ 2 := by
        have hIpos : 0 < invA2Int M b_k u_k := lt_of_lt_of_le (by positivity) hI_close.1
        unfold angMom
        constructor
        · rw [le_div_iff₀ hIpos]; nlinarith [hI_close.2, hh_pos']
        · rw [div_le_iff₀ hIpos]
          have h1 := mul_le_mul_of_nonneg_left hI_close.1 (by positivity : 0 ≤ h * (1 + η_k) ^ 2)
          have h2 : h * (1 + η_k) ^ 2 * (1 / (1 + η_k) ^ 2) = h := by
            field_simp [(by positivity : 1 + η_k ≠ 0)]
          linarith
      have hZ_int_err : |(∫ r in (0 : ℝ)..τ, angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2) - τ * h| ≤
          16 * h * η_k := by
        have hc : Continuous (fun r => angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2) :=
          continuous_const.div ((M.smooth.continuous.comp (continuous_evalPath b_k u_k)).pow 2)
            (fun r => pow_ne_zero 2 (M.pos _).ne')
        have hsub_eq : (∫ r in (0 : ℝ)..τ, angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2) - τ * h =
            ∫ r in (0 : ℝ)..τ, (angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2 - h) := by
          have hs := intervalIntegral.integral_sub
            (f := fun r => angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2)
            (g := fun _ => h)
            (hc.intervalIntegrable (μ := volume) 0 τ)
            ((continuous_const (y := h)).intervalIntegrable (μ := volume) 0 τ)
          simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hs
          exact hs.symm
        rw [hsub_eq]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
          (f := fun r => angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2 - h)
          (C := 16 * h * η_k) fun r hr => by
            rw [Set.uIoc_of_le hτ_mem.1] at hr
            have hr1 : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr.1.le, le_trans hr.2 hτ_mem.2⟩
            obtain ⟨ha1, ha_hi⟩ := ha_close_r r hr1
            have ha_sq_ge : (1 : ℝ) ≤ (M.warp (evalPath b_k u_k r)) ^ 2 := by nlinarith
            have ha_sq_le : (M.warp (evalPath b_k u_k r)) ^ 2 ≤ (1 + η_k) ^ 2 :=
              pow_le_pow_left₀ (by linarith) ha_hi 2
            have hhi : angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2 ≤ h * (1 + η_k) ^ 2 :=
              le_trans (div_le_self (by linarith [hJ_close.1, hh_pos']) ha_sq_ge) hJ_close.2
            have hlo : h / (1 + η_k) ^ 2 ≤ angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2 :=
              div_le_div₀ (by linarith [hJ_close.1, hh_pos']) hJ_close.1 (pow_pos (M.pos _) 2) ha_sq_le
            have hup_diff : h * (1 + η_k) ^ 2 - h ≤ 16 * h * η_k := by
              have hη_nn : 0 ≤ η_k := by dsimp only [η_k]; positivity
              nlinarith [W.hh_pos]
            have hlo_diff : h - h / (1 + η_k) ^ 2 ≤ 16 * h * η_k := by
              have hη_nn : 0 ≤ η_k := by dsimp only [η_k]; positivity
              have hrew : h - h / (1 + η_k) ^ 2 = h * (2 * η_k + η_k ^ 2) / (1 + η_k) ^ 2 := by
                field_simp [(by linarith : 1 + η_k ≠ 0)] <;> ring
              rw [hrew]
              have hdiv := div_le_self (by positivity : 0 ≤ h * (2 * η_k + η_k ^ 2)) (by nlinarith : (1 : ℝ) ≤ (1 + η_k) ^ 2)
              nlinarith [W.hh_pos]
            rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith, by linarith⟩
        rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hτ_mem.1] at hnorm
        have hmul : 16 * h * η_k * τ ≤ 16 * h * η_k := by
          have : 0 ≤ 16 * h * η_k := by dsimp only [η_k]; positivity
          nlinarith [hτ_mem.2]
        linarith
      have hz_err : |(zStar + 2 * Real.pi * s + 2 * Real.pi * (qSeq (φ k) : ℝ)) - p_loop.2.2| ≤
          |wSeq (φ k) - zStar| + 16 * h * η_k := by
        have hp3 : p_loop.2.2 = W.z (seq k) + (jNat : ℝ) * h +
            ∫ r in (0 : ℝ)..τ, angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2 := rfl
        have hangle : (jNat : ℝ) * h + τ * h = 2 * Real.pi * s := by
          dsimp only [τ, h]
          have hNne : (W.N : ℝ) ≠ 0 := by positivity
          field_simp [hNne] <;> ring
        have hrew : (zStar + 2 * Real.pi * s + 2 * Real.pi * (qSeq (φ k) : ℝ)) - p_loop.2.2 =
            -(wSeq (φ k) - zStar) -
              ((∫ r in (0 : ℝ)..τ, angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2) - τ * h) := by
          rw [hp3]; dsimp only [wSeq, seq]; linarith
        rw [hrew]
        have htri := abs_sub_le (-(wSeq (φ k) - zStar)) 0
          ((∫ r in (0 : ℝ)..τ, angMom M h b_k u_k / (M.warp (evalPath b_k u_k r)) ^ 2) - τ * h)
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith
      have hd := t3Dist_le_of_t3Shift (fun b => (hM_bounds b).2)
        p_loop (0, yStar, zStar + 2 * Real.pi * s) (0, mSeq (φ k), qSeq (φ k))
      simp only [t3Shift, Int.cast_zero, mul_zero, add_zero] at hd
      linarith
  -- Assemble all five conjuncts of `refutation_gekhtman_conjecture_4_1`.
  refine ⟨M, W.N, W.hN3, agent, W.seg, W.hpursuit, ?_, ?_, hsubseq, ?_⟩
  · -- Conjunct 2: equal segment lengths at every `t ≥ 0` (by `z`-translation symmetry of `geoCurve`).
    intro t _ i j
    have hseg_i : W.seg i t =
        geoCurve W.B W.hh_pos.le W.hsmall (W.x t, W.y t) (W.z t + (i.1 : ℝ) * h) :=
      funext (W.hseg_eq i t)
    have hseg_j : W.seg j t =
        geoCurve W.B W.hh_pos.le W.hsmall (W.x t, W.y t) (W.z t + (j.1 : ℝ) * h) :=
      funext (W.hseg_eq j t)
    unfold curveLength gNorm gNormSq
    refine intervalIntegral.integral_congr fun s _ => ?_
    rw [hseg_i, hseg_j,
      (hasDerivAt_geoCurve W.B W.hh_pos.le W.hsmall (W.x t, W.y t) (W.z t + (i.1 : ℝ) * h) s).deriv,
      (hasDerivAt_geoCurve W.B W.hh_pos.le W.hsmall (W.x t, W.y t) (W.z t + (j.1 : ℝ) * h) s).deriv]
    rfl
  · -- Conjunct 3: total loop length `≥ 2π` for all `t ≥ 0`.
    intro t ht
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin W.N) _ => W.hlen_lo t ht i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have heq : (W.N : ℝ) * (2 * Real.pi / (W.N : ℝ)) = 2 * Real.pi :=
      mul_div_cancel₀ _ (by positivity : (W.N : ℝ) ≠ 0)
    linarith
  · -- Conjunct 5: no 1-periodic loop `α` on `T³` satisfies `ConvergesModRot`.
    intro α ⟨k_per, hper⟩ hconv_rot
    obtain ⟨T, hT⟩ := hconv_rot (Real.pi / 8) (by positivity)
    obtain ⟨seq0, z0, hseq0_top, _, hseq0_conv⟩ := hsubseq 0
    obtain ⟨seqP, zP, hseqP_top, _, hseqP_conv⟩ := hsubseq Real.pi
    -- Find `t₁ ≥ T` where `pursuitLoop ... t₁` is uniformly within `π / 8` of `(0, 0, z0 + 2π s)`.
    obtain ⟨K0a, hK0a⟩ := (Filter.tendsto_atTop_atTop.mp hseq0_top) T
    obtain ⟨K0b, hK0b⟩ := hseq0_conv (Real.pi / 8) (by positivity)
    let t₁ : ℝ := seq0 (max K0a K0b)
    have ht₁_ge : T ≤ t₁ := hK0a _ (le_max_left _ _)
    have ht₁_close : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        t3Dist M (pursuitLoop W.N hNpos W.seg t₁ s) (0, 0, z0 + 2 * Real.pi * s) < Real.pi / 8 :=
      hK0b _ (le_max_right _ _)
    obtain ⟨c₁, hc₁⟩ := hT t₁ ht₁_ge
    -- Find `t₂ ≥ T` where `pursuitLoop ... t₂` is uniformly within `π / 8` of `(0, π, zP + 2π s)`.
    obtain ⟨KPa, hKPa⟩ := (Filter.tendsto_atTop_atTop.mp hseqP_top) T
    obtain ⟨KPb, hKPb⟩ := hseqP_conv (Real.pi / 8) (by positivity)
    let t₂ : ℝ := seqP (max KPa KPb)
    have ht₂_ge : T ≤ t₂ := hKPa _ (le_max_left _ _)
    have ht₂_close : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        t3Dist M (pursuitLoop W.N hNpos W.seg t₂ s) (0, Real.pi, zP + 2 * Real.pi * s) < Real.pi / 8 :=
      hKPb _ (le_max_right _ _)
    obtain ⟨c₂, hc₂⟩ := hT t₂ ht₂_ge
    -- At `u := c₂`: first shift `u - c₁` into `[0, 1]` via `n := Int.floor (c₂ - c₁)`.
    let n : ℤ := Int.floor (c₂ - c₁)
    let s₀ : ℝ := (c₂ - c₁) - (n : ℝ)
    have hs₀_mem : s₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (c₂ - c₁)]⟩
    have hc₂_eq : c₂ = (s₀ + c₁) + (n : ℝ) := by dsimp only [s₀]; ring
    have hα_shift : (α c₂).2.1 = (α (s₀ + c₁)).2.1 + 2 * Real.pi * ((n * k_per.2.1 : ℤ) : ℝ) := by
      rw [hc₂_eq, isT3Loop_add_int hper (s₀ + c₁) n]
      rfl
    -- Bound `distS1 (α c₂).2.1 0 < π / 4` using `t₁` and periodicity of `α`.
    have h_near0 : distS1 (α c₂).2.1 0 < Real.pi / 4 := by
      rw [hα_shift, distS1_add_int]
      have h1 : distS1 (pursuitLoop W.N hNpos W.seg t₁ s₀).2.1 (α (s₀ + c₁)).2.1 < Real.pi / 8 :=
        lt_of_le_of_lt (distS1_le_t3Dist M _ _) (hc₁ s₀ hs₀_mem)
      have h2 : distS1 (pursuitLoop W.N hNpos W.seg t₁ s₀).2.1 0 < Real.pi / 8 :=
        lt_of_le_of_lt (distS1_le_t3Dist M (pursuitLoop W.N hNpos W.seg t₁ s₀)
          (0, 0, z0 + 2 * Real.pi * s₀)) (ht₁_close s₀ hs₀_mem)
      have htri := distS1_triangle (α (s₀ + c₁)).2.1 (pursuitLoop W.N hNpos W.seg t₁ s₀).2.1 0
      rw [distS1_symm (α (s₀ + c₁)).2.1 (pursuitLoop W.N hNpos W.seg t₁ s₀).2.1] at htri
      linarith
    -- Bound `distS1 (α c₂).2.1 π < π / 4` using `t₂` at `s = 0`.
    have h_nearP : distS1 (α c₂).2.1 Real.pi < Real.pi / 4 := by
      have h1 : distS1 (pursuitLoop W.N hNpos W.seg t₂ 0).2.1 (α (0 + c₂)).2.1 < Real.pi / 8 :=
        lt_of_le_of_lt (distS1_le_t3Dist M _ _) (hc₂ 0 ⟨le_rfl, zero_le_one⟩)
      rw [zero_add] at h1
      have h2 : distS1 (pursuitLoop W.N hNpos W.seg t₂ 0).2.1 Real.pi < Real.pi / 8 :=
        lt_of_le_of_lt (distS1_le_t3Dist M (pursuitLoop W.N hNpos W.seg t₂ 0)
          (0, Real.pi, zP + 2 * Real.pi * 0)) (ht₂_close 0 ⟨le_rfl, zero_le_one⟩)
      have htri := distS1_triangle (α c₂).2.1 (pursuitLoop W.N hNpos W.seg t₂ 0).2.1 Real.pi
      rw [distS1_symm (α c₂).2.1 (pursuitLoop W.N hNpos W.seg t₂ 0).2.1] at htri
      linarith
    -- Contradiction: `π = distS1 0 π ≤ distS1 0 (α c₂).2.1 + distS1 (α c₂).2.1 π < π / 2`!
    have htri := distS1_triangle 0 (α c₂).2.1 Real.pi
    rw [distS1_zero_pi, distS1_symm 0 (α c₂).2.1] at htri
    linarith [Real.pi_pos]

end GekhtmanPursuit
