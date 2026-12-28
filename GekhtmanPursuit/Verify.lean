/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import GekhtmanPursuit

/-!
# Axiom Verification for `GekhtmanPursuit`

Prints the axiom dependencies of 122 explicitly listed declarations in
`GekhtmanPursuit` (`Metric.lean`, `GeodesicBVP.lean`, `InjRadius.lean`, `Dynamics.lean`) to
certify pure-kernel Lean 4 verification using only standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

-- Metric.lean
#print axioms GekhtmanPursuit.chiCutoff_nonneg
#print axioms GekhtmanPursuit.chiCutoff_le_one
#print axioms GekhtmanPursuit.chiCutoff_eq_one
#print axioms GekhtmanPursuit.chiCutoff_eq_zero
#print axioms GekhtmanPursuit.chiCutoff_contDiff
#print axioms GekhtmanPursuit.expSinGlue_zero_of_nonpos
#print axioms GekhtmanPursuit.tendsto_expSinGlue_zero
#print axioms GekhtmanPursuit.hasDerivAt_expSinGlue
#print axioms GekhtmanPursuit.differentiable_expSinGlue
#print axioms GekhtmanPursuit.contDiff_expSinGlue
#print axioms GekhtmanPursuit.aLocal_eq_separated
#print axioms GekhtmanPursuit.contDiff_aLocal
#print axioms GekhtmanPursuit.aLocal_nonneg
#print axioms GekhtmanPursuit.aLocal_le_one
#print axioms GekhtmanPursuit.aLocal_zero_of_ge
#print axioms GekhtmanPursuit.aLocal_zero_of_nonpos
#print axioms GekhtmanPursuit.wrapPi_add_int_mul_two_pi
#print axioms GekhtmanPursuit.wrapPi_add_two_pi
#print axioms GekhtmanPursuit.abs_wrapPi_le_pi
#print axioms GekhtmanPursuit.wrapPi_eq_sub_of_abs_lt_pi
#print axioms GekhtmanPursuit.wrapPi_eq_self
#print axioms GekhtmanPursuit.gekhtmanWarp_eq_one_add_aLocal
#print axioms GekhtmanPursuit.gekhtmanWarp_periodic_x
#print axioms GekhtmanPursuit.gekhtmanWarp_periodic_y
#print axioms GekhtmanPursuit.gekhtmanWarp_ge_one
#print axioms GekhtmanPursuit.gekhtmanWarp_le_two
#print axioms GekhtmanPursuit.gekhtmanWarp_eq_on_small
#print axioms GekhtmanPursuit.gekhtmanWarp_contDiff
#print axioms GekhtmanPursuit.gekhtmanWarp_zero_x
#print axioms GekhtmanPursuit.deriv_gekhtmanWarp_x_at_zero
#print axioms GekhtmanPursuit.deriv_gekhtmanWarp_y_at_zero
#print axioms GekhtmanPursuit.gekhtman_metric_smooth_and_ge_one
#print axioms GekhtmanPursuit.hasDerivAt_gekhtmanWarp_x_small
#print axioms GekhtmanPursuit.hasDerivAt_gekhtmanWarp_y_small
#print axioms GekhtmanPursuit.baseGrad_gekhtmanWarp_small
#print axioms GekhtmanPursuit.abs_baseGrad_gekhtmanWarp_small
#print axioms GekhtmanPursuit.baseGrad_gekhtmanWarp_lip_strip
#print axioms GekhtmanPursuit.warpedMetric_global_C2_bounds

-- GeodesicBVP.lean
#print axioms GekhtmanPursuit.clamp01_of_mem
#print axioms GekhtmanPursuit.continuous_clamp01
#print axioms GekhtmanPursuit.greenScalar_zero
#print axioms GekhtmanPursuit.greenScalar_one
#print axioms GekhtmanPursuit.greenScalarDeriv_zero
#print axioms GekhtmanPursuit.hasDerivAt_greenScalar
#print axioms GekhtmanPursuit.hasDerivAt_greenScalarDeriv
#print axioms GekhtmanPursuit.abs_greenScalar_le
#print axioms GekhtmanPursuit.hasDerivAt_greenOp
#print axioms GekhtmanPursuit.hasDerivAt_greenOpDeriv
#print axioms GekhtmanPursuit.greenOp_zero
#print axioms GekhtmanPursuit.greenOp_one
#print axioms GekhtmanPursuit.continuous_evalPath
#print axioms GekhtmanPursuit.continuous_baseGrad
#print axioms GekhtmanPursuit.continuous_bvpAccel
#print axioms GekhtmanPursuit.MetricBounds.Kbvp_pos
#print axioms GekhtmanPursuit.invA2Int_bounds
#print axioms GekhtmanPursuit.angMom_bounds
#print axioms GekhtmanPursuit.dist_bvpOp_le
#print axioms GekhtmanPursuit.bvpOp_contractingWith
#print axioms GekhtmanPursuit.bvpFixed_eq
#print axioms GekhtmanPursuit.norm_bvpFixed_le
#print axioms GekhtmanPursuit.dist_bvpFixed_le
#print axioms GekhtmanPursuit.geoCurve_base_eq_evalPath
#print axioms GekhtmanPursuit.hasDerivAt_geoCurve
#print axioms GekhtmanPursuit.geoCurve_isC1
#print axioms GekhtmanPursuit.geoCurve_endpoints
#print axioms GekhtmanPursuit.geoCurve_const_speed
#print axioms GekhtmanPursuit.curveLength_geoCurve_sq
#print axioms GekhtmanPursuit.poincare_Icc_zero_one
#print axioms GekhtmanPursuit.curveEnergy_ge_geoCurve
#print axioms GekhtmanPursuit.geoCurve_isUniqueShortestGeodesic
#print axioms GekhtmanPursuit.exists_metricBounds_gekhtman
#print axioms GekhtmanPursuit.exists_N0_for_bounds
#print axioms GekhtmanPursuit.unique_shortest_fiber_geodesic
#print axioms GekhtmanPursuit.pursuit_velocity_asymptotic
#print axioms GekhtmanPursuit.pursuitVel_norm_le_one
#print axioms GekhtmanPursuit.pursuitVel_eq_for_any_z
#print axioms GekhtmanPursuit.pursuitVel_lipschitz

-- InjRadius.lean
#print axioms GekhtmanPursuit.t3Shift_add
#print axioms GekhtmanPursuit.isShortestGeodesic_t3Shift_right
#print axioms GekhtmanPursuit.isUniqueShortestGeodesic_t3Shift_right
#print axioms GekhtmanPursuit.coord_diff_le_curveLength
#print axioms GekhtmanPursuit.continuous_evalPathGen
#print axioms GekhtmanPursuit.continuous_bvpAccelGen
#print axioms GekhtmanPursuit.invA2IntGen_bounds
#print axioms GekhtmanPursuit.abs_angMomGen_le
#print axioms GekhtmanPursuit.dist_bvpOpGen_le
#print axioms GekhtmanPursuit.bvpOpGen_contractingWith
#print axioms GekhtmanPursuit.bvpFixedGen_eq
#print axioms GekhtmanPursuit.geoCurveGen_base_eq_evalPathGen
#print axioms GekhtmanPursuit.hasDerivAt_geoCurveGen
#print axioms GekhtmanPursuit.geoCurveGen_isC1
#print axioms GekhtmanPursuit.geoCurveGen_endpoints
#print axioms GekhtmanPursuit.geoCurveGen_const_speed
#print axioms GekhtmanPursuit.curveLength_geoCurveGen_sq
#print axioms GekhtmanPursuit.curveEnergy_ge_geoCurveGen
#print axioms GekhtmanPursuit.geoCurveGen_isUniqueShortestGeodesic
#print axioms GekhtmanPursuit.exists_hasInjRadius

-- Dynamics.lean
#print axioms GekhtmanPursuit.Icc_mem_nhdsGE_of_Ico
#print axioms GekhtmanPursuit.exists_global_autonomous_ODE
#print axioms GekhtmanPursuit.phaseA_lt_phaseB
#print axioms GekhtmanPursuit.sin_phaseA
#print axioms GekhtmanPursuit.cos_phaseA
#print axioms GekhtmanPursuit.sin_phaseB
#print axioms GekhtmanPursuit.cos_phaseB
#print axioms GekhtmanPursuit.cos_le_neg_quarter_on_strip
#print axioms GekhtmanPursuit.H_phaseA_le
#print axioms GekhtmanPursuit.H_phaseB_ge
#print axioms GekhtmanPursuit.exists_lt_of_hasDerivAt_pos
#print axioms GekhtmanPursuit.exists_gt_of_hasDerivAt_neg
#print axioms GekhtmanPursuit.build_pursuit_orbit
#print axioms GekhtmanPursuit.cyclic_pursuit_infinite_winding
#print axioms GekhtmanPursuit.abs_wrapPi_le_sub_int
#print axioms GekhtmanPursuit.distS1_nonneg
#print axioms GekhtmanPursuit.distS1_symm
#print axioms GekhtmanPursuit.distS1_triangle
#print axioms GekhtmanPursuit.distS1_add_int
#print axioms GekhtmanPursuit.distS1_zero_pi
#print axioms GekhtmanPursuit.t3Dist_le_of_t3Shift
#print axioms GekhtmanPursuit.distS1_le_t3Dist
#print axioms GekhtmanPursuit.isT3Loop_add_int
#print axioms GekhtmanPursuit.pursuitLoop_piecewise_constant_speed
#print axioms GekhtmanPursuit.refutation_gekhtman_conjecture_4_1
