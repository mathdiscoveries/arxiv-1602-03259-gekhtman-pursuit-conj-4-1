/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Smooth Warped 3-Torus Metric, Derivative Formulas, and Uniform Bounds

Proves `gekhtman_metric_smooth_and_ge_one`:
- `chiCutoff` is `C^∞`, lies in `[0, 1]`, equals `1` on `|t| ≤ 1/2`, and vanishes on `|t| ≥ 1`.
- `expSinGlue P Q` is `C^∞` for all polynomials `P, Q : ℝ[X]` by induction on derivative order.
- `gekhtmanWarp` is `C^∞`, `2π`-periodic in `x` and `y`, takes values in `[1, 2]`, matches
  `1 + exp(-1/x) [1 + (4/5) sin(y - 1/x)]` on `0 < x < 1/2`, and has vanishing gradient on `x = 0`,
  so every fiber `s ↦ (0, y₀, z₀ + 2π s)` is a closed geodesic.
- Establishes global uniform `C²` bounds (`M₁`, `M₂`) for `gekhtmanWarp` and exact local
  `O(exp(-1/x) / x²)` / `O(exp(-1/x) / x⁴)` derivative formulas on `(0, 1/2)`.
-/

@[expose] public section

namespace GekhtmanPursuit

open scoped Topology
open Polynomial Real Filter Set

/-! ## Cutoff Function `chiCutoff` -/

lemma chiCutoff_nonneg (t : ℝ) : 0 ≤ chiCutoff t :=
  Real.smoothTransition.nonneg _

lemma chiCutoff_le_one (t : ℝ) : chiCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma chiCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : chiCutoff t = 1 := by
  unfold chiCutoff
  apply Real.smoothTransition.one_of_one_le
  have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg t]) ht
  linarith

lemma chiCutoff_eq_zero {t : ℝ} (ht : 3 / 4 ≤ |t|) : chiCutoff t = 0 := by
  unfold chiCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]
    nlinarith [abs_nonneg t]
  linarith

lemma chiCutoff_contDiff {n : ℕ∞} : ContDiff ℝ n chiCutoff := by
  unfold chiCutoff
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

/-! ## Smoothness of Oscillatory Flat Functions `expSinGlue` -/

/-- Oscillatory flat building block `(P(t⁻¹) cos(t⁻¹) + Q(t⁻¹) sin(t⁻¹)) * expNegInvGlue t`. -/
noncomputable def expSinGlue (P Q : ℝ[X]) (t : ℝ) : ℝ :=
  (P.eval t⁻¹ * Real.cos t⁻¹ + Q.eval t⁻¹ * Real.sin t⁻¹) * expNegInvGlue t

lemma expSinGlue_zero_of_nonpos (P Q : ℝ[X]) {t : ℝ} (ht : t ≤ 0) :
    expSinGlue P Q t = 0 := by
  simp [expSinGlue, expNegInvGlue.zero_of_nonpos ht]

lemma tendsto_expSinGlue_zero (P Q : ℝ[X]) :
    Tendsto (expSinGlue P Q) (𝓝 0) (𝓝 0) := by
  have hP := (expNegInvGlue.tendsto_polynomial_inv_mul_zero P).abs
  have hQ := (expNegInvGlue.tendsto_polynomial_inv_mul_zero Q).abs
  simp only [abs_zero] at hP hQ
  have hsum : Tendsto (fun t => |P.eval t⁻¹ * expNegInvGlue t| + |Q.eval t⁻¹ * expNegInvGlue t|)
      (𝓝 0) (𝓝 0) := by
    simpa using hP.add hQ
  have hbound : ∀ t : ℝ, |expSinGlue P Q t| ≤
      |P.eval t⁻¹ * expNegInvGlue t| + |Q.eval t⁻¹ * expNegInvGlue t| := by
    intro t
    have hnn : 0 ≤ expNegInvGlue t := expNegInvGlue.nonneg t
    have hrew : expSinGlue P Q t =
        (P.eval t⁻¹ * expNegInvGlue t) * Real.cos t⁻¹ +
        (Q.eval t⁻¹ * expNegInvGlue t) * Real.sin t⁻¹ := by
      unfold expSinGlue; ring
    rw [hrew]
    calc |(P.eval t⁻¹ * expNegInvGlue t) * Real.cos t⁻¹ +
          (Q.eval t⁻¹ * expNegInvGlue t) * Real.sin t⁻¹|
        ≤ |(P.eval t⁻¹ * expNegInvGlue t) * Real.cos t⁻¹| +
          |(Q.eval t⁻¹ * expNegInvGlue t) * Real.sin t⁻¹| := abs_add_le _ _
      _ = |P.eval t⁻¹ * expNegInvGlue t| * |Real.cos t⁻¹| +
          |Q.eval t⁻¹ * expNegInvGlue t| * |Real.sin t⁻¹| := by
          rw [abs_mul (P.eval t⁻¹ * expNegInvGlue t), abs_mul (Q.eval t⁻¹ * expNegInvGlue t)]
      _ ≤ |P.eval t⁻¹ * expNegInvGlue t| * 1 + |Q.eval t⁻¹ * expNegInvGlue t| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
      _ = |P.eval t⁻¹ * expNegInvGlue t| + |Q.eval t⁻¹ * expNegInvGlue t| := by ring
  have habs_zero : Tendsto (fun t => |expSinGlue P Q t|) (𝓝 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => abs_nonneg _) hbound
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)

lemma hasDerivAt_expSinGlue (P Q : ℝ[X]) (t : ℝ) :
    HasDerivAt (expSinGlue P Q)
      (expSinGlue (X ^ 2 * (P - derivative (R := ℝ) P - Q))
                  (X ^ 2 * (Q - derivative (R := ℝ) Q + P)) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [expSinGlue_zero_of_nonpos _ _ ht.le]
    refine (hasDerivAt_const _ 0).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds ht] with y hy
    exact expSinGlue_zero_of_nonpos _ _ hy.le
  · rw [expSinGlue_zero_of_nonpos _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    have hlim := tendsto_expSinGlue_zero (P * X) (Q * X)
    refine (hlim.mono_left inf_le_left).congr fun x => ?_
    simp only [slope_def_field, sub_zero, expSinGlue, expNegInvGlue.zero, mul_zero,
      eval_mul, eval_X, div_eq_mul_inv]
    ring
  · have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hP : HasDerivAt (fun y : ℝ => P.eval y⁻¹) ((derivative P).eval t⁻¹ * -(t ^ 2)⁻¹) t :=
      (P.hasDerivAt t⁻¹).comp t hinv
    have hQ : HasDerivAt (fun y : ℝ => Q.eval y⁻¹) ((derivative Q).eval t⁻¹ * -(t ^ 2)⁻¹) t :=
      (Q.hasDerivAt t⁻¹).comp t hinv
    have hcos : HasDerivAt (fun y : ℝ => Real.cos y⁻¹) (-Real.sin t⁻¹ * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_cos t⁻¹).comp t hinv
    have hsin : HasDerivAt (fun y : ℝ => Real.sin y⁻¹) (Real.cos t⁻¹ * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin t⁻¹).comp t hinv
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹)) t :=
      hinv.neg.exp
    have hPQ : HasDerivAt (fun y : ℝ => P.eval y⁻¹ * Real.cos y⁻¹ + Q.eval y⁻¹ * Real.sin y⁻¹)
        (((derivative P).eval t⁻¹ * -(t ^ 2)⁻¹ * Real.cos t⁻¹ +
            P.eval t⁻¹ * (-Real.sin t⁻¹ * -(t ^ 2)⁻¹)) +
          ((derivative Q).eval t⁻¹ * -(t ^ 2)⁻¹ * Real.sin t⁻¹ +
            Q.eval t⁻¹ * (Real.cos t⁻¹ * -(t ^ 2)⁻¹))) t :=
      (hP.mul hcos).add (hQ.mul hsin)
    have hcomb : HasDerivAt (fun y : ℝ =>
        (P.eval y⁻¹ * Real.cos y⁻¹ + Q.eval y⁻¹ * Real.sin y⁻¹) * Real.exp (-y⁻¹)) _ t :=
      hPQ.mul hexp
    have hev : expSinGlue P Q =ᶠ[𝓝 t] (fun y : ℝ =>
        (P.eval y⁻¹ * Real.cos y⁻¹ + Q.eval y⁻¹ * Real.sin y⁻¹) * Real.exp (-y⁻¹)) := by
      filter_upwards [lt_mem_nhds ht] with y hy
      simp [expSinGlue, expNegInvGlue, hy.not_ge]
    refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [expSinGlue, expNegInvGlue, ht.not_ge, ↓reduceIte, eval_mul, eval_pow, eval_X,
      eval_sub, eval_add]
    have ht_ne : t ≠ 0 := ht.ne'
    field_simp [ht_ne]
    ring

lemma differentiable_expSinGlue (P Q : ℝ[X]) : Differentiable ℝ (expSinGlue P Q) :=
  fun t => (hasDerivAt_expSinGlue P Q t).differentiableAt

lemma contDiff_expSinGlue {n : ℕ∞} (P Q : ℝ[X]) : ContDiff ℝ n (expSinGlue P Q) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing P Q with
  | zero => exact contDiff_zero.2 (differentiable_expSinGlue P Q).continuous
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨differentiable_expSinGlue P Q, by simp, ?_⟩
    convert! ihm (X ^ 2 * (P - derivative (R := ℝ) P - Q))
                 (X ^ 2 * (Q - derivative (R := ℝ) Q + P)) using 2
    funext t
    exact (hasDerivAt_expSinGlue P Q t).deriv

/-! ## Local Bump `aLocal` and Principal Periodic Representative `wrapPi` -/

/-- Non-periodized local warping bump on `ℝ²`, zero outside `(0, 3/4) × ℝ`,
with topological support contained in `[0, 1/√2] × ℝ`. -/
noncomputable def aLocal (b : BasePoint) : ℝ :=
  chiCutoff b.1 * expNegInvGlue b.1 * (1 + (4 / 5 : ℝ) * Real.sin (b.2 - b.1⁻¹))

lemma aLocal_eq_separated (b : BasePoint) :
    aLocal b = chiCutoff b.1 *
      (expNegInvGlue b.1 + (4 / 5 : ℝ) * Real.sin b.2 * expSinGlue 1 0 b.1 -
        (4 / 5 : ℝ) * Real.cos b.2 * expSinGlue 0 1 b.1) := by
  unfold aLocal expSinGlue
  rw [Real.sin_sub]
  simp only [eval_one, eval_zero, one_mul, zero_mul, add_zero, zero_add]
  ring

lemma contDiff_aLocal {n : ℕ∞} : ContDiff ℝ n aLocal := by
  have heq : aLocal = fun b : BasePoint =>
      chiCutoff b.1 * (expNegInvGlue b.1 + (4 / 5 : ℝ) * Real.sin b.2 * expSinGlue 1 0 b.1 -
        (4 / 5 : ℝ) * Real.cos b.2 * expSinGlue 0 1 b.1) :=
    funext aLocal_eq_separated
  rw [heq]
  have h1 : ContDiff ℝ n (fun b : BasePoint => chiCutoff b.1) :=
    chiCutoff_contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ n (fun b : BasePoint => expNegInvGlue b.1) :=
    expNegInvGlue.contDiff.comp contDiff_fst
  have h3 : ContDiff ℝ n (fun b : BasePoint => Real.sin b.2) :=
    Real.contDiff_sin.comp contDiff_snd
  have h4 : ContDiff ℝ n (fun b : BasePoint => Real.cos b.2) :=
    Real.contDiff_cos.comp contDiff_snd
  have h5 : ContDiff ℝ n (fun b : BasePoint => expSinGlue 1 0 b.1) :=
    (contDiff_expSinGlue 1 0).comp contDiff_fst
  have h6 : ContDiff ℝ n (fun b : BasePoint => expSinGlue 0 1 b.1) :=
    (contDiff_expSinGlue 0 1).comp contDiff_fst
  exact h1.mul ((h2.add ((contDiff_const.mul h3).mul h5)).sub ((contDiff_const.mul h4).mul h6))

lemma aLocal_nonneg (b : BasePoint) : 0 ≤ aLocal b := by
  unfold aLocal
  have h1 : 0 ≤ chiCutoff b.1 := chiCutoff_nonneg b.1
  have h2 : 0 ≤ expNegInvGlue b.1 := expNegInvGlue.nonneg b.1
  have h3 : 0 ≤ 1 + (4 / 5 : ℝ) * Real.sin (b.2 - b.1⁻¹) := by
    have hsin := Real.neg_one_le_sin (b.2 - b.1⁻¹)
    linarith
  exact mul_nonneg (mul_nonneg h1 h2) h3

lemma aLocal_le_one (b : BasePoint) : aLocal b ≤ 1 := by
  unfold aLocal
  by_cases ht : b.1 ≤ 0
  · simp [expNegInvGlue.zero_of_nonpos ht]
  · by_cases hbig : 3 / 4 ≤ |b.1|
    · simp [chiCutoff_eq_zero hbig]
    · have ht_pos : 0 < b.1 := lt_of_not_ge ht
      have ht_lt : b.1 < 3 / 4 := by
        have h1 : |b.1| < 3 / 4 := lt_of_not_ge hbig
        rwa [abs_of_pos ht_pos] at h1
      have hchi : chiCutoff b.1 ≤ 1 := chiCutoff_le_one b.1
      have hexp : expNegInvGlue b.1 ≤ Real.exp (-1) := by
        simp only [expNegInvGlue, not_le.mpr ht_pos, ↓reduceIte]
        refine Real.exp_le_exp.mpr ?_
        have hinv : (1 : ℝ) ≤ b.1⁻¹ := (one_le_inv₀ ht_pos).mpr (by linarith)
        linarith
      have hsin : 1 + (4 / 5 : ℝ) * Real.sin (b.2 - b.1⁻¹) ≤ 9 / 5 := by
        linarith [Real.sin_le_one (b.2 - b.1⁻¹)]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) he1
      have h1 : chiCutoff b.1 * expNegInvGlue b.1 ≤ 1 / 2 := by
        calc chiCutoff b.1 * expNegInvGlue b.1
            ≤ 1 * Real.exp (-1) := mul_le_mul hchi hexp (expNegInvGlue.nonneg _) zero_le_one
          _ ≤ 1 / 2 := by linarith
      have hnn : 0 ≤ 1 + (4 / 5 : ℝ) * Real.sin (b.2 - b.1⁻¹) := by
        linarith [Real.neg_one_le_sin (b.2 - b.1⁻¹)]
      have h2 := mul_le_mul h1 hsin hnn (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith

lemma aLocal_zero_of_ge {b : BasePoint} (hb : 3 / 4 ≤ |b.1|) : aLocal b = 0 := by
  simp [aLocal, chiCutoff_eq_zero hb]

lemma aLocal_zero_of_nonpos {b : BasePoint} (hb : b.1 ≤ 0) : aLocal b = 0 := by
  simp [aLocal, expNegInvGlue.zero_of_nonpos hb]

lemma wrapPi_add_int_mul_two_pi (x : ℝ) (k : ℤ) :
    wrapPi (x + 2 * Real.pi * (k : ℝ)) = wrapPi x := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  unfold wrapPi
  have hdiv : (x + 2 * Real.pi * (k : ℝ)) / (2 * Real.pi) = x / (2 * Real.pi) + (k : ℝ) := by
    field_simp [h2pi]
  rw [hdiv, round_add_intCast, Int.cast_add]
  ring

lemma wrapPi_add_two_pi (x : ℝ) : wrapPi (x + 2 * Real.pi) = wrapPi x := by
  simpa using wrapPi_add_int_mul_two_pi x 1

lemma abs_wrapPi_le_pi (x : ℝ) : |wrapPi x| ≤ Real.pi := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold wrapPi
  have hfac : x - 2 * Real.pi * (round (x / (2 * Real.pi)) : ℝ) =
      (2 * Real.pi) * (x / (2 * Real.pi) - (round (x / (2 * Real.pi)) : ℝ)) := by
    field_simp [h2pi_pos.ne']
  rw [hfac, abs_mul, abs_of_pos h2pi_pos]
  have hr := abs_sub_round (x / (2 * Real.pi))
  nlinarith

lemma wrapPi_eq_sub_of_abs_lt_pi {x : ℝ} {k : ℤ} (h : |x - 2 * Real.pi * (k : ℝ)| < Real.pi) :
    wrapPi x = x - 2 * Real.pi * (k : ℝ) := by
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  unfold wrapPi
  have hround : round (x / (2 * Real.pi)) = k := by
    have hdiv : |x / (2 * Real.pi) - (k : ℝ)| < 1 / 2 := by
      have heq : x / (2 * Real.pi) - (k : ℝ) = (x - 2 * Real.pi * (k : ℝ)) / (2 * Real.pi) := by
        field_simp [h2pi_pos.ne']
      rw [heq, abs_div, abs_of_pos h2pi_pos]
      exact (div_lt_iff₀ h2pi_pos).mpr (by linarith)
    have h1 := abs_sub_round (x / (2 * Real.pi))
    have hdiff : |(round (x / (2 * Real.pi)) : ℝ) - (k : ℝ)| < 1 := by
      have htri : |(round (x / (2 * Real.pi)) : ℝ) - (k : ℝ)| ≤
          |(round (x / (2 * Real.pi)) : ℝ) - x / (2 * Real.pi)| + |x / (2 * Real.pi) - (k : ℝ)| :=
        abs_sub_le _ _ _
      rw [abs_sub_comm (round (x / (2 * Real.pi)) : ℝ) (x / (2 * Real.pi))] at htri
      linarith
    have hint : |(round (x / (2 * Real.pi)) - k : ℤ)| < 1 := by
      exact_mod_cast (by simpa [Int.cast_sub] using hdiff : |((round (x / (2 * Real.pi)) - k : ℤ) : ℝ)| < (1 : ℤ))
    rw [abs_lt] at hint
    omega
  rw [hround]

lemma wrapPi_eq_self {x : ℝ} (hx : |x| < Real.pi) : wrapPi x = x := by
  simpa using wrapPi_eq_sub_of_abs_lt_pi (k := 0) (by simpa using hx)

lemma gekhtmanWarp_eq_one_add_aLocal (b : BasePoint) :
    gekhtmanWarp b = 1 + aLocal (wrapPi b.1, b.2) := rfl

lemma gekhtmanWarp_periodic_x (x y : ℝ) :
    gekhtmanWarp (x + 2 * Real.pi, y) = gekhtmanWarp (x, y) := by
  simp [gekhtmanWarp, wrapPi_add_two_pi]

lemma gekhtmanWarp_periodic_y (x y : ℝ) :
    gekhtmanWarp (x, y + 2 * Real.pi) = gekhtmanWarp (x, y) := by
  unfold gekhtmanWarp
  have harg : y + 2 * Real.pi - (wrapPi x)⁻¹ = (y - (wrapPi x)⁻¹) + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

lemma gekhtmanWarp_ge_one (b : BasePoint) : 1 ≤ gekhtmanWarp b := by
  rw [gekhtmanWarp_eq_one_add_aLocal]
  linarith [aLocal_nonneg (wrapPi b.1, b.2)]

lemma gekhtmanWarp_le_two (b : BasePoint) : gekhtmanWarp b ≤ 2 := by
  rw [gekhtmanWarp_eq_one_add_aLocal]
  linarith [aLocal_le_one (wrapPi b.1, b.2)]

lemma gekhtmanWarp_eq_on_small {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    gekhtmanWarp (x, y) = 1 + Real.exp (-1 / x) * (1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x)) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hwx : wrapPi x = x := wrapPi_eq_self (by rw [abs_of_pos hx0]; linarith)
  have hchi : chiCutoff x = 1 := chiCutoff_eq_one (by rw [abs_of_pos hx0]; linarith)
  unfold gekhtmanWarp
  rw [hwx, hchi, one_mul]
  simp [expNegInvGlue, not_le.mpr hx0, neg_div, one_div]

lemma gekhtmanWarp_contDiff {n : ℕ∞} : ContDiff ℝ n gekhtmanWarp := by
  rw [contDiff_iff_contDiffAt]
  intro ⟨x₀, y₀⟩
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let k : ℤ := round (x₀ / (2 * Real.pi))
  by_cases hmid : |wrapPi x₀| < 2
  · have hev : gekhtmanWarp =ᶠ[𝓝 (x₀, y₀)]
        fun b : BasePoint => 1 + aLocal (b.1 - 2 * Real.pi * (k : ℝ), b.2) := by
      have hopen : IsOpen {b : BasePoint | |b.1 - x₀| < 1 / 2} :=
        isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
      have hmem : (x₀, y₀) ∈ {b : BasePoint | |b.1 - x₀| < 1 / 2} := by norm_num
      filter_upwards [hopen.mem_nhds hmem] with ⟨x, y⟩ hxy
      change |x - x₀| < 1 / 2 at hxy
      have hdist : |x - 2 * Real.pi * (k : ℝ)| < Real.pi := by
        have htri : |x - 2 * Real.pi * (k : ℝ)| ≤ |x - x₀| + |x₀ - 2 * Real.pi * (k : ℝ)| :=
          abs_sub_le _ _ _
        change |x₀ - 2 * Real.pi * (k : ℝ)| < 2 at hmid
        linarith
      rw [gekhtmanWarp_eq_one_add_aLocal, wrapPi_eq_sub_of_abs_lt_pi hdist]
    have hsm : ContDiffAt ℝ n (fun b : BasePoint => 1 + aLocal (b.1 - 2 * Real.pi * (k : ℝ), b.2))
        (x₀, y₀) :=
      contDiffAt_const.add
        (contDiff_aLocal.contDiffAt.comp (x₀, y₀)
          ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd))
    exact hsm.congr_of_eventuallyEq hev
  · have hge2 : 2 ≤ |wrapPi x₀| := le_of_not_gt hmid
    have hev : gekhtmanWarp =ᶠ[𝓝 (x₀, y₀)] fun _ : BasePoint => (1 : ℝ) := by
      have hopen : IsOpen {b : BasePoint | |b.1 - x₀| < 1 / 2} :=
        isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const
      have hmem : (x₀, y₀) ∈ {b : BasePoint | |b.1 - x₀| < 1 / 2} := by norm_num
      filter_upwards [hopen.mem_nhds hmem] with ⟨x, y⟩ hxy
      change |x - x₀| < 1 / 2 at hxy
      have hwx_ge : 3 / 4 ≤ |wrapPi x| := by
        let j : ℤ := round (x / (2 * Real.pi))
        by_contra hlt
        have hlt' : |wrapPi x| < 3 / 4 := lt_of_not_ge hlt
        have hdist : |x₀ - 2 * Real.pi * (j : ℝ)| < Real.pi := by
          have htri : |x₀ - 2 * Real.pi * (j : ℝ)| ≤ |x₀ - x| + |x - 2 * Real.pi * (j : ℝ)| :=
            abs_sub_le _ _ _
          rw [abs_sub_comm x₀ x] at htri
          change |x - 2 * Real.pi * (j : ℝ)| < 3 / 4 at hlt'
          linarith
        have hwx0 := wrapPi_eq_sub_of_abs_lt_pi hdist
        have htri : |wrapPi x₀| ≤ |x₀ - x| + |wrapPi x| := by
          rw [hwx0]; exact abs_sub_le _ _ _
        rw [abs_sub_comm x₀ x] at htri
        linarith
      rw [gekhtmanWarp_eq_one_add_aLocal, aLocal_zero_of_ge hwx_ge, add_zero]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Canonical `WarpedMetric` instance for `gekhtmanWarp`. -/
noncomputable def gekhtmanMetric : WarpedMetric where
  warp := gekhtmanWarp
  smooth := gekhtmanWarp_contDiff
  periodic_x := gekhtmanWarp_periodic_x
  periodic_y := gekhtmanWarp_periodic_y
  pos b := lt_of_lt_of_le zero_lt_one (gekhtmanWarp_ge_one b)

/-! ## Derivatives on `x = 0` and `(0, 1/2)`, and `gekhtman_metric_smooth_and_ge_one` -/

lemma gekhtmanWarp_zero_x (y : ℝ) : gekhtmanWarp (0, y) = 1 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hw0 : wrapPi 0 = 0 := wrapPi_eq_self (by simp; linarith)
  simp [gekhtmanWarp, hw0]

lemma deriv_gekhtmanWarp_x_at_zero (y : ℝ) :
    deriv (fun x => gekhtmanWarp (x, y)) 0 = 0 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hev : (fun x => gekhtmanWarp (x, y)) =ᶠ[𝓝 0] (fun x => 1 + aLocal (x, y)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -Real.pi < 0) (by linarith : (0 : ℝ) < Real.pi)] with x hx
    rw [gekhtmanWarp_eq_one_add_aLocal, wrapPi_eq_self (abs_lt.mpr hx)]
  have hderiv : HasDerivAt (fun x => 1 + aLocal (x, y)) 0 0 := by
    have hsep : (fun x => 1 + aLocal (x, y)) =
        fun x => 1 + chiCutoff x * (expNegInvGlue x + (4 / 5 : ℝ) * Real.sin y * expSinGlue 1 0 x -
          (4 / 5 : ℝ) * Real.cos y * expSinGlue 0 1 x) :=
      funext fun x => congrArg (1 + ·) (aLocal_eq_separated (x, y))
    rw [hsep]
    have hchi : HasDerivAt chiCutoff (deriv chiCutoff 0) 0 :=
      (chiCutoff_contDiff (n := 1)).differentiable (by norm_num) 0 |>.hasDerivAt
    have he1 : HasDerivAt expNegInvGlue 0 0 := by
      have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0
      simpa using h
    have he2 : HasDerivAt (expSinGlue 1 0) 0 0 := by
      have h := hasDerivAt_expSinGlue 1 0 0
      simpa [expSinGlue_zero_of_nonpos] using h
    have he3 : HasDerivAt (expSinGlue 0 1) 0 0 := by
      have h := hasDerivAt_expSinGlue 0 1 0
      simpa [expSinGlue_zero_of_nonpos] using h
    have hinner := (he1.add (he2.const_mul ((4 / 5 : ℝ) * Real.sin y))).sub
      (he3.const_mul ((4 / 5 : ℝ) * Real.cos y))
    have hmul := hchi.mul hinner
    have hadd := hmul.const_add 1
    refine hadd.congr_deriv ?_
    simp [expNegInvGlue.zero, expSinGlue_zero_of_nonpos]
  exact (hderiv.congr_of_eventuallyEq hev).deriv

lemma deriv_gekhtmanWarp_y_at_zero (y : ℝ) :
    deriv (fun y' => gekhtmanWarp (0, y')) y = 0 := by
  have hconst : (fun y' => gekhtmanWarp (0, y')) = fun _ => 1 := funext gekhtmanWarp_zero_x
  rw [hconst]
  exact deriv_const y 1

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
  refine ⟨gekhtmanMetric, rfl, fun b => ⟨gekhtmanWarp_ge_one b, gekhtmanWarp_le_two b⟩,
    fun x y hx0 hx1 => gekhtmanWarp_eq_on_small hx0 hx1, fun y₀ z₀ => ?_⟩
  let α : ℝ → T3Point := fun s => (0, y₀, z₀ + 2 * Real.pi * s)
  have hα_deriv : ∀ s : ℝ, HasDerivAt α (0, 0, 2 * Real.pi) s := fun s =>
    let hz : HasDerivAt (fun r => z₀ + 2 * Real.pi * r) (2 * Real.pi) s :=
      (((hasDerivAt_id' s).const_mul (2 * Real.pi)).const_add z₀).congr_deriv (by ring)
    (hasDerivAt_const s (0 : ℝ)).prodMk ((hasDerivAt_const s y₀).prodMk hz)
  have hderiv_eq : deriv α = fun _ => (0, 0, 2 * Real.pi) := funext fun s => (hα_deriv s).deriv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.add (contDiff_const.mul contDiff_id)))
  · refine ⟨(0, 0, 1), by decide, fun s => ?_⟩
    simp only [t3Shift, Int.cast_zero, Int.cast_one, mul_zero, add_zero, mul_one]
    ext <;> ring
  · intro s
    simp only [hderiv_eq, gekhtmanMetric, α, deriv_const, deriv_gekhtmanWarp_x_at_zero,
      mul_zero, zero_mul]
  · intro s
    simp only [hderiv_eq, gekhtmanMetric, α, deriv_const, deriv_gekhtmanWarp_y_at_zero,
      mul_zero, zero_mul]
  · intro s
    have hconst : (fun t : ℝ => (gekhtmanMetric.warp ((α t).1, (α t).2.1)) ^ 2 * (deriv α t).2.2) =
        fun _ => 2 * Real.pi := by
      funext t
      simp [hderiv_eq, gekhtmanMetric, α, gekhtmanWarp_zero_x]
    rw [hconst]
    exact deriv_const s _

/-! ## Explicit Local Partial Derivatives on `(0, 1/2)` and Global `C²` Uniform Bounds -/

/-- Exact `x`-partial derivative of `gekhtmanWarp` on `0 < x < 1/2`. -/
lemma hasDerivAt_gekhtmanWarp_x_small {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt (fun x' => gekhtmanWarp (x', y))
      (Real.exp (-1 / x) * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x) + Real.cos (y - 1 / x))) / x ^ 2) x := by
  have hev : (fun x' => gekhtmanWarp (x', y)) =ᶠ[𝓝 x]
      fun x' => 1 + Real.exp (-1 / x') * (1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x')) := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with x' hx'
    exact gekhtmanWarp_eq_on_small hx'.1 hx'.2
  have hinv : HasDerivAt (fun x' : ℝ => 1 / x') (-(x ^ 2)⁻¹) x := by
    simpa [one_div] using hasDerivAt_inv hx0.ne'
  have hexp : HasDerivAt (fun x' : ℝ => Real.exp (-1 / x'))
      (Real.exp (-1 / x) * (x ^ 2)⁻¹) x := by
    have hneg : HasDerivAt (fun x' : ℝ => -(1 / x')) ((x ^ 2)⁻¹) x :=
      hinv.neg.congr_deriv (by ring)
    have h1 : HasDerivAt (fun x' : ℝ => -1 / x') ((x ^ 2)⁻¹) x :=
      hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => by ring)
    exact h1.exp
  have hsin : HasDerivAt (fun x' : ℝ => 1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x'))
      ((4 / 5 : ℝ) * Real.cos (y - 1 / x) * (x ^ 2)⁻¹) x := by
    have hsub : HasDerivAt (fun x' : ℝ => y - 1 / x') ((x ^ 2)⁻¹) x :=
      (hinv.const_sub y).congr_deriv (by ring)
    exact ((hsub.sin.const_mul (4 / 5 : ℝ)).const_add 1).congr_deriv (by ring)
  have hprod : HasDerivAt (fun x' : ℝ =>
      1 + Real.exp (-1 / x') * (1 + (4 / 5 : ℝ) * Real.sin (y - 1 / x'))) _ x :=
    (hexp.mul hsin).const_add 1
  refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
  have hxne : x ≠ 0 := hx0.ne'
  field_simp [hxne]
  ring

/-- Exact `y`-partial derivative of `gekhtmanWarp` on `0 < x < 1/2`. -/
lemma hasDerivAt_gekhtmanWarp_y_small {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    HasDerivAt (fun y' => gekhtmanWarp (x, y'))
      ((4 / 5 : ℝ) * Real.exp (-1 / x) * Real.cos (y - 1 / x)) y := by
  have heq : (fun y' => gekhtmanWarp (x, y')) =
      fun y' => 1 + Real.exp (-1 / x) * (1 + (4 / 5 : ℝ) * Real.sin (y' - 1 / x)) :=
    funext fun y' => gekhtmanWarp_eq_on_small hx0 hx1
  rw [heq]
  have hs : HasDerivAt (fun y' : ℝ => Real.sin (y' - 1 / x)) (Real.cos (y - 1 / x)) y :=
    (((hasDerivAt_id' y).sub_const (1 / x)).sin).congr_deriv (by ring)
  have h1 := (((hs.const_mul (4 / 5 : ℝ)).const_add 1).const_mul (Real.exp (-1 / x))).const_add 1
  exact h1.congr_deriv (by ring)

lemma baseGrad_gekhtmanWarp_small {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    baseGrad gekhtmanWarp (x, y) =
      (Real.exp (-1 / x) * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x) + Real.cos (y - 1 / x))) / x ^ 2,
       (4 / 5 : ℝ) * Real.exp (-1 / x) * Real.cos (y - 1 / x)) :=
  Prod.ext (hasDerivAt_gekhtmanWarp_x_small hx0 hx1).deriv
    (hasDerivAt_gekhtmanWarp_y_small hx0 hx1).deriv

lemma abs_baseGrad_gekhtmanWarp_small {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    |(baseGrad gekhtmanWarp (x, y)).1| ≤ 3 * Real.exp (-1 / x) / x ^ 2 ∧
      |(baseGrad gekhtmanWarp (x, y)).2| ≤ Real.exp (-1 / x) := by
  rw [baseGrad_gekhtmanWarp_small hx0 hx1]
  constructor
  · rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hx0)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg x)
    have htri : |1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x) + Real.cos (y - 1 / x))| ≤ 3 := by
      have h1 := Real.abs_sin_le_one (y - 1 / x)
      have h2 := Real.abs_cos_le_one (y - 1 / x)
      have h3 : |Real.sin (y - 1 / x) + Real.cos (y - 1 / x)| ≤ 2 := by
        linarith [abs_add_le (Real.sin (y - 1 / x)) (Real.cos (y - 1 / x))]
      have h4 : |1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x) + Real.cos (y - 1 / x))| ≤
          |1| + |(4 / 5 : ℝ) * (Real.sin (y - 1 / x) + Real.cos (y - 1 / x))| := abs_add_le _ _
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), abs_one] at h4
      linarith
    have hmul := mul_le_mul_of_nonneg_left htri (Real.exp_pos (-1 / x)).le
    linarith
  · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
      abs_of_pos (Real.exp_pos _)]
    have hcos := Real.abs_cos_le_one (y - 1 / x)
    nlinarith [Real.exp_pos (-1 / x)]

/-- Explicit local Lipschitz bound on `baseGrad gekhtmanWarp` inside `[x₁, x₂] × ℝ ⊂ (0, 1/2) × ℝ`:
every second partial is bounded by `20 * exp(-1 / x₂) / x₁^4`. -/
lemma baseGrad_gekhtmanWarp_lip_strip {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < 1 / 2)
    {b₁ b₂ : BasePoint} (hb₁ : b₁.1 ∈ Set.Icc x₁ x₂) (hb₂ : b₂.1 ∈ Set.Icc x₁ x₂) :
    let L : ℝ := 20 * Real.exp (-1 / x₂) / x₁ ^ 4
    |(baseGrad gekhtmanWarp b₁).1 - (baseGrad gekhtmanWarp b₂).1| ≤
        L * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) ∧
      |(baseGrad gekhtmanWarp b₁).2 - (baseGrad gekhtmanWarp b₂).2| ≤
        L * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) := by
  intro L
  have hx₁_pos : 0 < x₁ := hx₁
  have hx₁_le1 : x₁ ≤ 1 := by linarith
  have hL_nn : 0 ≤ L := by positivity
  -- Helper: on `[x₁, x₂]`, for any `t ∈ [x₁, x₂]`, `exp(-1/t) ≤ exp(-1/x₂)` and `1/t^k ≤ 1/x₁^k`.
  have hdom_x : ∀ t ∈ Set.Icc x₁ x₂, 0 < t ∧ t < 1 / 2 ∧
      Real.exp (-1 / t) ≤ Real.exp (-1 / x₂) ∧
      1 / t ^ 2 ≤ 1 / x₁ ^ 4 ∧ 1 / t ^ 3 ≤ 1 / x₁ ^ 4 ∧ 1 / t ^ 4 ≤ 1 / x₁ ^ 4 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx₁ ht.1
    have ht1 : t < 1 / 2 := lt_of_le_of_lt ht.2 hx₂
    have hexp : Real.exp (-1 / t) ≤ Real.exp (-1 / x₂) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : 1 / x₂ ≤ 1 / t := one_div_le_one_div_of_le ht0 ht.2
      rw [neg_div, neg_div]
      linarith
    have hx₁2 : x₁ ^ 2 ≤ 1 := by nlinarith
    have hx₁4 : x₁ ^ 4 ≤ x₁ ^ 2 := by nlinarith [sq_nonneg x₁]
    have hx₁3 : x₁ ^ 4 ≤ x₁ ^ 3 := by nlinarith [sq_nonneg x₁]
    have ht2 : x₁ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx₁.le ht.1 2
    have ht3 : x₁ ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hx₁.le ht.1 3
    have ht4 : x₁ ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ hx₁.le ht.1 4
    exact ⟨ht0, ht1, hexp,
      one_div_le_one_div_of_le (pow_pos hx₁ 4) (le_trans hx₁4 ht2),
      one_div_le_one_div_of_le (pow_pos hx₁ 4) (le_trans hx₁3 ht3),
      one_div_le_one_div_of_le (pow_pos hx₁ 4) ht4⟩
  -- Bound the `x`-derivative and `y`-derivative of `(baseGrad gekhtmanWarp).1` on `Icc x₁ x₂ × ℝ`.
  have h1_x : ∀ (y : ℝ), ∀ t ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun x' => (baseGrad gekhtmanWarp (x', y)).1)
        (Real.exp (-1 / t) *
          (((1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) +
            (4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 4 -
           2 * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) / t ^ 3)) t := by
    intro y t ht
    obtain ⟨ht0, ht1, _, _, _, _⟩ := hdom_x t ht
    have hev : (fun x' => (baseGrad gekhtmanWarp (x', y)).1) =ᶠ[𝓝 t]
        fun x' => Real.exp (-1 / x') *
          (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x') + Real.cos (y - 1 / x'))) / x' ^ 2 := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with x' hx'
      rw [baseGrad_gekhtmanWarp_small hx'.1 hx'.2]
    have hinv : HasDerivAt (fun x' : ℝ => 1 / x') (-(t ^ 2)⁻¹) t := by
      simpa [one_div] using hasDerivAt_inv ht0.ne'
    have hexp : HasDerivAt (fun x' : ℝ => Real.exp (-1 / x')) (Real.exp (-1 / t) * (t ^ 2)⁻¹) t := by
      have hneg : HasDerivAt (fun x' : ℝ => -(1 / x')) ((t ^ 2)⁻¹) t :=
        hinv.neg.congr_deriv (by ring)
      have h1 : HasDerivAt (fun x' : ℝ => -1 / x') ((t ^ 2)⁻¹) t :=
        hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => by ring)
      exact h1.exp
    have hsub : HasDerivAt (fun x' : ℝ => y - 1 / x') ((t ^ 2)⁻¹) t :=
      (hinv.const_sub y).congr_deriv (by ring)
    have hsc : HasDerivAt (fun x' : ℝ => 1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x') + Real.cos (y - 1 / x')))
        ((4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t)) * (t ^ 2)⁻¹) t :=
      (((hsub.sin.add hsub.cos).const_mul (4 / 5 : ℝ)).const_add 1).congr_deriv (by ring)
    have hpow2 : HasDerivAt (fun x' : ℝ => x' ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have hquot : HasDerivAt (fun x' : ℝ =>
        Real.exp (-1 / x') *
          (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / x') + Real.cos (y - 1 / x'))) / x' ^ 2) _ t :=
      (hexp.mul hsc).div hpow2 (pow_ne_zero 2 ht0.ne')
    refine (hquot.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Pi.mul_apply]
    set S := Real.sin (y - 1 / t)
    set C := Real.cos (y - 1 / t)
    field_simp [ht0.ne']
  have h1_x_bound : ∀ (y : ℝ), ∀ t ∈ Set.Icc x₁ x₂,
      |deriv (fun x' => (baseGrad gekhtmanWarp (x', y)).1) t| ≤ L := by
    intro y t ht
    rw [(h1_x y t ht).deriv]
    obtain ⟨ht0, _, hexp, _, ht3, ht4⟩ := hdom_x t ht
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hsc1 : |1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))| ≤ 3 := by
      have h1 := Real.abs_sin_le_one (y - 1 / t)
      have h2 := Real.abs_cos_le_one (y - 1 / t)
      have h3 := abs_add_le (Real.sin (y - 1 / t)) (Real.cos (y - 1 / t))
      have h4 := abs_add_le (1 : ℝ) ((4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t)))
      rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)] at h4
      linarith
    have hsc2 : |(4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))| ≤ 2 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
      have h1 := Real.abs_cos_le_one (y - 1 / t)
      have h2 := Real.abs_sin_le_one (y - 1 / t)
      have h3 := abs_sub_le (Real.cos (y - 1 / t)) 0 (Real.sin (y - 1 / t))
      simp only [sub_zero, zero_sub, abs_neg] at h3
      linarith
    have hbr : |((1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) +
          (4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 4 -
        2 * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) / t ^ 3| ≤
        20 / x₁ ^ 4 := by
      have hsub := abs_sub_le
        (((1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) +
          (4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 4) 0
        (2 * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) / t ^ 3)
      simp only [sub_zero, zero_sub, abs_neg] at hsub
      have hA : |((1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) +
          (4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 4| ≤ 5 / x₁ ^ 4 := by
        rw [abs_div, abs_of_pos (pow_pos ht0 4)]
        have hnum := abs_add_le (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t)))
          ((4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t)))
        have h1 : _ / t ^ 4 ≤ 5 / t ^ 4 := div_le_div_of_nonneg_right (by linarith) (pow_pos ht0 4).le
        have h2 : 5 / t ^ 4 ≤ 5 / x₁ ^ 4 := by
          have := mul_le_mul_of_nonneg_left ht4 (by norm_num : (0 : ℝ) ≤ 5)
          simpa [div_eq_mul_inv] using this
        linarith
      have hB : |2 * (1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))) / t ^ 3| ≤
          6 / x₁ ^ 4 := by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos ht0 3)]
        have h1 : 2 * |1 + (4 / 5 : ℝ) * (Real.sin (y - 1 / t) + Real.cos (y - 1 / t))| / t ^ 3 ≤
            6 / t ^ 3 :=
          div_le_div_of_nonneg_right (by linarith) (pow_pos ht0 3).le
        have h2 : 6 / t ^ 3 ≤ 6 / x₁ ^ 4 := by
          have := mul_le_mul_of_nonneg_left ht3 (by norm_num : (0 : ℝ) ≤ 6)
          simpa [div_eq_mul_inv] using this
        linarith
      have h56 : 5 / x₁ ^ 4 + 6 / x₁ ^ 4 ≤ 20 / x₁ ^ 4 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by norm_num) (pow_pos hx₁ 4).le
      linarith
    have hmul := mul_le_mul hexp hbr (abs_nonneg _) (Real.exp_pos _).le
    have hL_eq : L = Real.exp (-1 / x₂) * (20 / x₁ ^ 4) := by dsimp only [L]; ring
    linarith
  have h1_y_bound : ∀ t ∈ Set.Icc x₁ x₂, ∀ y : ℝ,
      HasDerivAt (fun y' => (baseGrad gekhtmanWarp (t, y')).1)
        (Real.exp (-1 / t) * ((4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 2) y ∧
      |Real.exp (-1 / t) * ((4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))) / t ^ 2| ≤ L := by
    intro t ht y
    obtain ⟨ht0, ht1, hexp, ht2, _, _⟩ := hdom_x t ht
    have hfn : (fun y' => (baseGrad gekhtmanWarp (t, y')).1) =
        fun y' => Real.exp (-1 / t) * (1 + (4 / 5 : ℝ) * (Real.sin (y' - 1 / t) + Real.cos (y' - 1 / t))) / t ^ 2 :=
      funext fun y' => congrArg Prod.fst (baseGrad_gekhtmanWarp_small ht0 ht1)
    constructor
    · rw [hfn]
      have hlin := (hasDerivAt_id' y).sub_const (1 / t)
      have hs := hlin.sin
      have hc := hlin.cos
      exact ((((hs.add hc).const_mul (4 / 5 : ℝ)).const_add 1).const_mul (Real.exp (-1 / t))).div_const
        (t ^ 2) |>.congr_deriv (by ring)
    · rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht0 2)]
      have hsc : |(4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        have h1 := Real.abs_cos_le_one (y - 1 / t)
        have h2 := Real.abs_sin_le_one (y - 1 / t)
        have h3 := abs_sub_le (Real.cos (y - 1 / t)) 0 (Real.sin (y - 1 / t))
        simp only [sub_zero, zero_sub, abs_neg] at h3
        linarith
      have h1 : Real.exp (-1 / t) * |(4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))| / t ^ 2 ≤
          Real.exp (-1 / x₂) * 2 / x₁ ^ 4 := by
        have hm := mul_le_mul hexp hsc (abs_nonneg _) (Real.exp_pos _).le
        have hdiv : Real.exp (-1 / t) * |(4 / 5 : ℝ) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t))| / t ^ 2 ≤
            Real.exp (-1 / x₂) * 2 / t ^ 2 := div_le_div_of_nonneg_right hm (pow_pos ht0 2).le
        have hdiv2 : Real.exp (-1 / x₂) * 2 / t ^ 2 ≤ Real.exp (-1 / x₂) * 2 / x₁ ^ 4 := by
          have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ Real.exp (-1 / x₂) * 2)
          simpa [div_eq_mul_inv] using this
        linarith
      have hL_ge : Real.exp (-1 / x₂) * 2 / x₁ ^ 4 ≤ L := by
        dsimp only [L]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-1 / x₂)]) (pow_pos hx₁ 4).le
      linarith
  -- Bound the `x`-derivative and `y`-derivative of `(baseGrad gekhtmanWarp).2` on `Icc x₁ x₂ × ℝ`.
  have h2_x : ∀ (y : ℝ), ∀ t ∈ Set.Icc x₁ x₂,
      HasDerivAt (fun x' => (baseGrad gekhtmanWarp (x', y)).2)
        ((4 / 5 : ℝ) * Real.exp (-1 / t) * (Real.cos (y - 1 / t) - Real.sin (y - 1 / t)) / t ^ 2) t := by
    intro y t ht
    obtain ⟨ht0, ht1, _, _, _, _⟩ := hdom_x t ht
    have hev : (fun x' => (baseGrad gekhtmanWarp (x', y)).2) =ᶠ[𝓝 t]
        fun x' => (4 / 5 : ℝ) * Real.exp (-1 / x') * Real.cos (y - 1 / x') := by
      filter_upwards [Ioo_mem_nhds ht0 ht1] with x' hx'
      rw [baseGrad_gekhtmanWarp_small hx'.1 hx'.2]
    have hinv : HasDerivAt (fun x' : ℝ => 1 / x') (-(t ^ 2)⁻¹) t := by
      simpa [one_div] using hasDerivAt_inv ht0.ne'
    have hexp : HasDerivAt (fun x' : ℝ => Real.exp (-1 / x')) (Real.exp (-1 / t) * (t ^ 2)⁻¹) t := by
      have hneg : HasDerivAt (fun x' : ℝ => -(1 / x')) ((t ^ 2)⁻¹) t :=
        hinv.neg.congr_deriv (by ring)
      have h1 : HasDerivAt (fun x' : ℝ => -1 / x') ((t ^ 2)⁻¹) t :=
        hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' => by ring)
      exact h1.exp
    have hsub : HasDerivAt (fun x' : ℝ => y - 1 / x') ((t ^ 2)⁻¹) t :=
      (hinv.const_sub y).congr_deriv (by ring)
    have hcos := hsub.cos
    have hprod : HasDerivAt (fun x' : ℝ =>
        (4 / 5 : ℝ) * Real.exp (-1 / x') * Real.cos (y - 1 / x')) _ t :=
      (hexp.const_mul (4 / 5 : ℝ)).mul hcos
    refine (hprod.congr_of_eventuallyEq hev).congr_deriv ?_
    field_simp [ht0.ne']
    ring
  have h2_x_bound : ∀ (y : ℝ), ∀ t ∈ Set.Icc x₁ x₂,
      |deriv (fun x' => (baseGrad gekhtmanWarp (x', y)).2) t| ≤ L := by
    intro y t ht
    rw [(h2_x y t ht).deriv]
    obtain ⟨ht0, _, hexp, ht2, _, _⟩ := hdom_x t ht
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
      abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht0 2)]
    have hsc : |Real.cos (y - 1 / t) - Real.sin (y - 1 / t)| ≤ 2 := by
      have h1 := Real.abs_cos_le_one (y - 1 / t)
      have h2 := Real.abs_sin_le_one (y - 1 / t)
      have h3 := abs_sub_le (Real.cos (y - 1 / t)) 0 (Real.sin (y - 1 / t))
      simp only [sub_zero, zero_sub, abs_neg] at h3
      linarith
    have h1 : (4 / 5 : ℝ) * Real.exp (-1 / t) * |Real.cos (y - 1 / t) - Real.sin (y - 1 / t)| / t ^ 2 ≤
        2 * Real.exp (-1 / x₂) / x₁ ^ 4 := by
      have hm : (4 / 5 : ℝ) * Real.exp (-1 / t) * |Real.cos (y - 1 / t) - Real.sin (y - 1 / t)| ≤
          2 * Real.exp (-1 / x₂) := by
        have h' := mul_le_mul hexp hsc (abs_nonneg _) (Real.exp_pos _).le
        linarith [Real.exp_pos (-1 / x₂)]
      have hd1 := div_le_div_of_nonneg_right hm (pow_pos ht0 2).le
      have hd2 : 2 * Real.exp (-1 / x₂) / t ^ 2 ≤ 2 * Real.exp (-1 / x₂) / x₁ ^ 4 := by
        have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (-1 / x₂))
        simpa [div_eq_mul_inv] using this
      linarith
    have hL_ge : 2 * Real.exp (-1 / x₂) / x₁ ^ 4 ≤ L := by
      dsimp only [L]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-1 / x₂)]) (pow_pos hx₁ 4).le
    linarith
  have h2_y_bound : ∀ t ∈ Set.Icc x₁ x₂, ∀ y : ℝ,
      HasDerivAt (fun y' => (baseGrad gekhtmanWarp (t, y')).2)
        (-(4 / 5 : ℝ) * Real.exp (-1 / t) * Real.sin (y - 1 / t)) y ∧
      |-(4 / 5 : ℝ) * Real.exp (-1 / t) * Real.sin (y - 1 / t)| ≤ L := by
    intro t ht y
    obtain ⟨ht0, ht1, hexp, ht2, _, _⟩ := hdom_x t ht
    have hfn : (fun y' => (baseGrad gekhtmanWarp (t, y')).2) =
        fun y' => (4 / 5 : ℝ) * Real.exp (-1 / t) * Real.cos (y' - 1 / t) :=
      funext fun y' => congrArg Prod.snd (baseGrad_gekhtmanWarp_small ht0 ht1)
    constructor
    · rw [hfn]
      have hc := ((hasDerivAt_id' y).sub_const (1 / t)).cos
      exact (hc.const_mul ((4 / 5 : ℝ) * Real.exp (-1 / t))).congr_deriv (by ring)
    · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5),
        abs_of_pos (Real.exp_pos _)]
      have h1 : (4 / 5 : ℝ) * Real.exp (-1 / t) * |Real.sin (y - 1 / t)| ≤ Real.exp (-1 / x₂) := by
        have hsin := Real.abs_sin_le_one (y - 1 / t)
        nlinarith [Real.exp_pos (-1 / t), Real.exp_pos (-1 / x₂)]
      have hinv4 : (1 : ℝ) ≤ 1 / x₁ ^ 4 := by
        rw [one_le_div (pow_pos hx₁ 4)]
        exact pow_le_one₀ hx₁.le hx₁_le1
      have hL_ge : Real.exp (-1 / x₂) ≤ L := by
        dsimp only [L]
        have h2 : Real.exp (-1 / x₂) ≤ Real.exp (-1 / x₂) / x₁ ^ 4 := by
          have := mul_le_mul_of_nonneg_left hinv4 (Real.exp_pos (-1 / x₂)).le
          simpa [div_eq_mul_inv] using this
        have h3 : Real.exp (-1 / x₂) / x₁ ^ 4 ≤ 20 * Real.exp (-1 / x₂) / x₁ ^ 4 :=
          div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-1 / x₂)]) (pow_pos hx₁ 4).le
        linarith
      linarith
  -- Apply 1D MVT in `x` (on `Icc x₁ x₂`) and in `y` (on `Set.univ`).
  constructor
  · have hx_step : |(baseGrad gekhtmanWarp (b₁.1, b₁.2)).1 - (baseGrad gekhtmanWarp (b₂.1, b₁.2)).1| ≤
        L * |b₁.1 - b₂.1| := by
      have hmvt := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_deriv_le
        (f := fun x' => (baseGrad gekhtmanWarp (x', b₁.2)).1)
        (fun t ht => (h1_x b₁.2 t ht).differentiableAt)
        (fun t ht => by simpa [Real.norm_eq_abs] using h1_x_bound b₁.2 t ht)
        hb₂ hb₁
      simpa [Real.norm_eq_abs] using hmvt
    have hy_step : |(baseGrad gekhtmanWarp (b₂.1, b₁.2)).1 - (baseGrad gekhtmanWarp (b₂.1, b₂.2)).1| ≤
        L * |b₁.2 - b₂.2| := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (f := fun y' => (baseGrad gekhtmanWarp (b₂.1, y')).1)
        (fun y _ => (h1_y_bound b₂.1 hb₂ y).1.differentiableAt)
        (fun y _ => by
          rw [(h1_y_bound b₂.1 hb₂ y).1.deriv, Real.norm_eq_abs]
          exact (h1_y_bound b₂.1 hb₂ y).2)
        (Set.mem_univ b₂.2) (Set.mem_univ b₁.2)
      simpa [Real.norm_eq_abs] using hmvt
    have htri := abs_sub_le (baseGrad gekhtmanWarp b₁).1
      (baseGrad gekhtmanWarp (b₂.1, b₁.2)).1 (baseGrad gekhtmanWarp b₂).1
    linarith
  · have hx_step : |(baseGrad gekhtmanWarp (b₁.1, b₁.2)).2 - (baseGrad gekhtmanWarp (b₂.1, b₁.2)).2| ≤
        L * |b₁.1 - b₂.1| := by
      have hmvt := (convex_Icc x₁ x₂).norm_image_sub_le_of_norm_deriv_le
        (f := fun x' => (baseGrad gekhtmanWarp (x', b₁.2)).2)
        (fun t ht => (h2_x b₁.2 t ht).differentiableAt)
        (fun t ht => by simpa [Real.norm_eq_abs] using h2_x_bound b₁.2 t ht)
        hb₂ hb₁
      simpa [Real.norm_eq_abs] using hmvt
    have hy_step : |(baseGrad gekhtmanWarp (b₂.1, b₁.2)).2 - (baseGrad gekhtmanWarp (b₂.1, b₂.2)).2| ≤
        L * |b₁.2 - b₂.2| := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (f := fun y' => (baseGrad gekhtmanWarp (b₂.1, y')).2)
        (fun y _ => (h2_y_bound b₂.1 hb₂ y).1.differentiableAt)
        (fun y _ => by
          rw [(h2_y_bound b₂.1 hb₂ y).1.deriv, Real.norm_eq_abs]
          exact (h2_y_bound b₂.1 hb₂ y).2)
        (Set.mem_univ b₂.2) (Set.mem_univ b₁.2)
      simpa [Real.norm_eq_abs] using hmvt
    have htri := abs_sub_le (baseGrad gekhtmanWarp b₁).2
      (baseGrad gekhtmanWarp (b₂.1, b₁.2)).2 (baseGrad gekhtmanWarp b₂).2
    linarith

/-- Global `C²` uniform bounds for any `WarpedMetric` on `T³`:
there exist `Amax, M1, M2 > 0` such that `M.warp ≤ Amax`, `baseGrad M.warp` has
components bounded by `M1`, and `M.warp` is `M1`-Lipschitz while `baseGrad M.warp` is
`M2`-Lipschitz (with respect to coordinate `ℓ¹` distance `|x₁ - x₂| + |y₁ - y₂|`). -/
lemma warpedMetric_global_C2_bounds (M : WarpedMetric) :
    ∃ (Amax M1 M2 : ℝ), 0 < Amax ∧ 0 < M1 ∧ 0 < M2 ∧
      (∀ b : BasePoint, M.warp b ≤ Amax) ∧
      (∀ b : BasePoint, |(baseGrad M.warp b).1| ≤ M1 ∧ |(baseGrad M.warp b).2| ≤ M1) ∧
      (∀ b₁ b₂ : BasePoint,
        |M.warp b₁ - M.warp b₂| ≤ M1 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) ∧
        |(baseGrad M.warp b₁).1 - (baseGrad M.warp b₂).1| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) ∧
        |(baseGrad M.warp b₁).2 - (baseGrad M.warp b₂).2| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|)) := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Periodicity helper: every point `b : BasePoint` shifts by `(2π k₁, 2π k₂)` into `K = [0, 2π] × [0, 2π]`.
  let K : Set BasePoint := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hshift_in : ∀ b : BasePoint, ∃ k₁ k₂ : ℤ,
      (b.1 + 2 * Real.pi * (k₁ : ℝ), b.2 + 2 * Real.pi * (k₂ : ℝ)) ∈ K := by
    intro ⟨x, y⟩
    refine ⟨-Int.floor (x / (2 * Real.pi)), -Int.floor (y / (2 * Real.pi)), ?_, ?_⟩
    · have hfl := Int.floor_le (x / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (x / (2 * Real.pi))
      simp only [Int.cast_neg, mul_neg]
      constructor
      · have := mul_le_mul_of_nonneg_left hfl hpi_pos.le
        have hmul : 2 * Real.pi * (x / (2 * Real.pi)) = x := mul_div_cancel₀ x hpi_pos.ne'
        linarith
      · have := mul_lt_mul_of_pos_left hlt hpi_pos
        have hmul : 2 * Real.pi * (x / (2 * Real.pi)) = x := mul_div_cancel₀ x hpi_pos.ne'
        linarith
    · have hfl := Int.floor_le (y / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (y / (2 * Real.pi))
      simp only [Int.cast_neg, mul_neg]
      constructor
      · have := mul_le_mul_of_nonneg_left hfl hpi_pos.le
        have hmul : 2 * Real.pi * (y / (2 * Real.pi)) = y := mul_div_cancel₀ y hpi_pos.ne'
        linarith
      · have := mul_lt_mul_of_pos_left hlt hpi_pos
        have hmul : 2 * Real.pi * (y / (2 * Real.pi)) = y := mul_div_cancel₀ y hpi_pos.ne'
        linarith
  have hper_int : ∀ (x y : ℝ) (k₁ k₂ : ℤ),
      M.warp (x + 2 * Real.pi * (k₁ : ℝ), y + 2 * Real.pi * (k₂ : ℝ)) = M.warp (x, y) := by
    intro x y k₁ k₂
    have hx : ∀ k : ℤ, ∀ u v : ℝ, M.warp (u + 2 * Real.pi * (k : ℝ), v) = M.warp (u, v) := by
      intro k
      refine Int.induction_on k (fun u v => by simp) (fun n ih u v => ?_) (fun n ih u v => ?_)
      · have h1 : u + 2 * Real.pi * ((n + 1 : ℤ) : ℝ) =
            (u + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by
          push_cast; ring
        rw [h1, M.periodic_x, ih]
      · have h1 : u + 2 * Real.pi * ((-↑n - 1 : ℤ) : ℝ) + 2 * Real.pi = u + 2 * Real.pi * ((-↑n : ℤ) : ℝ) := by
          push_cast; ring
        rw [← M.periodic_x, h1, ih]
    have hy : ∀ k : ℤ, ∀ u v : ℝ, M.warp (u, v + 2 * Real.pi * (k : ℝ)) = M.warp (u, v) := by
      intro k
      refine Int.induction_on k (fun u v => by simp) (fun n ih u v => ?_) (fun n ih u v => ?_)
      · have h1 : v + 2 * Real.pi * ((n + 1 : ℤ) : ℝ) =
            (v + 2 * Real.pi * ((n : ℤ) : ℝ)) + 2 * Real.pi := by
          push_cast; ring
        rw [h1, M.periodic_y, ih]
      · have h1 : v + 2 * Real.pi * ((-↑n - 1 : ℤ) : ℝ) + 2 * Real.pi = v + 2 * Real.pi * ((-↑n : ℤ) : ℝ) := by
          push_cast; ring
        rw [← M.periodic_y, h1, ih]
    rw [hx k₁, hy k₂]
  -- Extract `C^∞` smoothness of `fderiv` and scalar partial derivatives `g1, g2`.
  have h1s := contDiff_infty_iff_fderiv.mp M.smooth
  have hdiff : Differentiable ℝ M.warp := h1s.1
  have hfd_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ M.warp) := h1s.2
  have hfd_cont : Continuous (fderiv ℝ M.warp) := hfd_smooth.continuous
  let g1 : BasePoint → ℝ := fun b => fderiv ℝ M.warp b (1, 0)
  let g2 : BasePoint → ℝ := fun b => fderiv ℝ M.warp b (0, 1)
  have hg1_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g1 :=
    hfd_smooth.clm_apply contDiff_const
  have hg2_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g2 :=
    hfd_smooth.clm_apply contDiff_const
  have hg1_s := contDiff_infty_iff_fderiv.mp hg1_smooth
  have hg2_s := contDiff_infty_iff_fderiv.mp hg2_smooth
  have hg1_diff : Differentiable ℝ g1 := hg1_s.1
  have hg2_diff : Differentiable ℝ g2 := hg2_s.1
  have hg1_fd_cont : Continuous (fderiv ℝ g1) := hg1_s.2.continuous
  have hg2_fd_cont : Continuous (fderiv ℝ g2) := hg2_s.2.continuous
  -- Express `baseGrad M.warp b` in terms of `g1` and `g2`.
  have hpx_eq : ∀ b : BasePoint, (baseGrad M.warp b).1 = g1 b := by
    intro ⟨x, y⟩
    have h1 : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) x := (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact ((hdiff (x, y)).hasFDerivAt.comp_hasDerivAt x h1).deriv
  have hpy_eq : ∀ b : BasePoint, (baseGrad M.warp b).2 = g2 b := by
    intro ⟨x, y⟩
    have h1 : HasDerivAt (fun t : ℝ => (x, t)) (0, 1) y := (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact ((hdiff (x, y)).hasFDerivAt.comp_hasDerivAt y h1).deriv
  -- Periodicity of `fderiv` under lattice translation for any smooth periodic scalar function.
  have hper_fderiv : ∀ {F : BasePoint → ℝ}, Differentiable ℝ F →
      (∀ (x y : ℝ) (k₁ k₂ : ℤ),
        F (x + 2 * Real.pi * (k₁ : ℝ), y + 2 * Real.pi * (k₂ : ℝ)) = F (x, y)) →
      ∀ (b : BasePoint) (k₁ k₂ : ℤ),
        fderiv ℝ F (b.1 + 2 * Real.pi * (k₁ : ℝ), b.2 + 2 * Real.pi * (k₂ : ℝ)) = fderiv ℝ F b := by
    intro F hF_diff hF_per ⟨x, y⟩ k₁ k₂
    let sh : BasePoint → BasePoint := fun p => (p.1 + 2 * Real.pi * (k₁ : ℝ), p.2 + 2 * Real.pi * (k₂ : ℝ))
    have hcomp : F ∘ sh = F := funext fun ⟨u, v⟩ => hF_per u v k₁ k₂
    have hsh : HasFDerivAt sh (ContinuousLinearMap.id ℝ BasePoint) (x, y) := by
      have h1 : HasFDerivAt (fun p : BasePoint => p.1 + 2 * Real.pi * (k₁ : ℝ))
          (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
        (hasFDerivAt_fst (p := (x, y))).add_const _
      have h2 : HasFDerivAt (fun p : BasePoint => p.2 + 2 * Real.pi * (k₂ : ℝ))
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
        (hasFDerivAt_snd (p := (x, y))).add_const _
      have hid : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) =
          ContinuousLinearMap.id ℝ BasePoint :=
        ContinuousLinearMap.ext fun ⟨_, _⟩ => rfl
      rw [← hid]
      exact h1.prodMk h2
    have h := (hF_diff (sh (x, y))).hasFDerivAt.comp (x, y) hsh
    rw [hcomp, ContinuousLinearMap.comp_id] at h
    exact h.fderiv.symm
  have hfd_per := hper_fderiv hdiff hper_int
  have hg1_per : ∀ (x y : ℝ) (k₁ k₂ : ℤ),
      g1 (x + 2 * Real.pi * (k₁ : ℝ), y + 2 * Real.pi * (k₂ : ℝ)) = g1 (x, y) :=
    fun x y k₁ k₂ => congrArg (fun L => L (1, 0)) (hfd_per (x, y) k₁ k₂)
  have hg2_per : ∀ (x y : ℝ) (k₁ k₂ : ℤ),
      g2 (x + 2 * Real.pi * (k₁ : ℝ), y + 2 * Real.pi * (k₂ : ℝ)) = g2 (x, y) :=
    fun x y k₁ k₂ => congrArg (fun L => L (0, 1)) (hfd_per (x, y) k₁ k₂)
  have hg1_fd_per := hper_fderiv hg1_diff hg1_per
  have hg2_fd_per := hper_fderiv hg2_diff hg2_per
  -- Compactness bounds on `K = [0, 2π]²`, extended globally by periodicity!
  obtain ⟨A0, hA0⟩ := hK_comp.exists_bound_of_continuousOn M.smooth.continuous.continuousOn
  obtain ⟨C1, hC1⟩ := hK_comp.exists_bound_of_continuousOn hfd_cont.continuousOn
  obtain ⟨C2x, hC2x⟩ := hK_comp.exists_bound_of_continuousOn hg1_fd_cont.continuousOn
  obtain ⟨C2y, hC2y⟩ := hK_comp.exists_bound_of_continuousOn hg2_fd_cont.continuousOn
  let Amax := max 1 A0
  let M1 := max 1 C1
  let M2 := max 1 (max C2x C2y)
  have hA_all : ∀ b : BasePoint, M.warp b ≤ Amax := by
    intro b
    obtain ⟨k₁, k₂, hk⟩ := hshift_in b
    have h1 := hA0 _ hk
    rw [hper_int, Real.norm_eq_abs, abs_of_pos (M.pos b)] at h1
    exact le_trans h1 (le_max_right _ _)
  have hfd_all : ∀ b : BasePoint, ‖fderiv ℝ M.warp b‖ ≤ M1 := by
    intro b
    obtain ⟨k₁, k₂, hk⟩ := hshift_in b
    have h1 := hC1 _ hk
    rw [hfd_per] at h1
    exact le_trans h1 (le_max_right _ _)
  have hg1_fd_all : ∀ b : BasePoint, ‖fderiv ℝ g1 b‖ ≤ M2 := by
    intro b
    obtain ⟨k₁, k₂, hk⟩ := hshift_in b
    have h1 := hC2x _ hk
    rw [hg1_fd_per] at h1
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hg2_fd_all : ∀ b : BasePoint, ‖fderiv ℝ g2 b‖ ≤ M2 := by
    intro b
    obtain ⟨k₁, k₂, hk⟩ := hshift_in b
    have h1 := hC2y _ hk
    rw [hg2_fd_per] at h1
    exact le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hnorm10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  have hnorm01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  refine ⟨Amax, M1, M2, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hA_all, ?_, ?_⟩
  · intro b
    rw [hpx_eq, hpy_eq]
    constructor
    · calc |g1 b| = ‖fderiv ℝ M.warp b (1, 0)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ M.warp b‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M1 * 1 := by rw [hnorm10]; exact mul_le_mul_of_nonneg_right (hfd_all b) zero_le_one
        _ = M1 := mul_one _
    · calc |g2 b| = ‖fderiv ℝ M.warp b (0, 1)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ M.warp b‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M1 * 1 := by rw [hnorm01]; exact mul_le_mul_of_nonneg_right (hfd_all b) zero_le_one
        _ = M1 := mul_one _
  · intro b₁ b₂
    have hnorm_le_l1 : ‖b₁ - b₂‖ ≤ |b₁.1 - b₂.1| + |b₁.2 - b₂.2| := by
      rw [Prod.norm_def]
      simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hM2_nn : 0 ≤ M2 := le_trans zero_le_one (le_max_left _ _)
    have hw_lip : |M.warp b₁ - M.warp b₂| ≤ M1 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hdiff x) (fun x _ => hfd_all x) (Set.mem_univ b₂) (Set.mem_univ b₁)
      rw [Real.norm_eq_abs] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left hnorm_le_l1 (le_trans zero_le_one (le_max_left _ _)))
    have hg1_lip : |g1 b₁ - g1 b₂| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hg1_diff x) (fun x _ => hg1_fd_all x) (Set.mem_univ b₂) (Set.mem_univ b₁)
      rw [Real.norm_eq_abs] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left hnorm_le_l1 hM2_nn)
    have hg2_lip : |g2 b₁ - g2 b₂| ≤ M2 * (|b₁.1 - b₂.1| + |b₁.2 - b₂.2|) := by
      have hmvt := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => hg2_diff x) (fun x _ => hg2_fd_all x) (Set.mem_univ b₂) (Set.mem_univ b₁)
      rw [Real.norm_eq_abs] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left hnorm_le_l1 hM2_nn)
    refine ⟨hw_lip, ?_, ?_⟩
    · rw [hpx_eq, hpx_eq]; exact hg1_lip
    · rw [hpy_eq, hpy_eq]; exact hg2_lip

end GekhtmanPursuit
