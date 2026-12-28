---
note: "Front-Propagation-Unit-Speed-Formula"
lean_digest: "sha256:5b6e0b4464add825fc2e88f9355d44a2d278e1e5d0b7a1ef843800b2c6a3cd15"
---

<!-- generated:start -->
# Proof of The minimal time of front propagation as an integral along unit-speed paths

The record of the Lean proof of [[Front-Propagation-Unit-Speed-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.maximalSubsolution_front_isGLB_unitSpeed`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lipschitz-Weak-Gradient]]
- [[Convex-Subsolution-Ae-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (85): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_max_sub_max_le_max`, `abs_min_sub_min_le_max`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_comm`, `add_le_add`, `add_lt_add`, `add_mul`, `add_pos'`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_eq_mul_inv`, `div_le_div_iff₀`, `div_le_div_of_nonneg_left`, `div_le_iff₀`, `div_le_one`, `div_lt_div_iff₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `half_lt_self`, `half_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `ite_mul`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_zero`, `mul_comm`, `mul_div_assoc'`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_div_lt`, `one_div_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_smul`, `smul_sub`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (71): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `ConvexOn.continuousOn`, `ConvexOn.map_integral_le`, `ConvexOn.smul`, `Differentiable.differentiableAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.deriv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.div_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `abs_norm_sub_norm_le`, `contDiff_const`, `contDiff_id`, `convexOn_univ_norm`, `convex_univ`, `deriv_const'`, `differentiableAt_euclidean`, `dist_eq_norm`, `dist_self_sub_left`, `dist_zero_right`, `gradient.eq_1`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_neg_right`, `inner_smul_right`, `mem_ball_zero_iff`, `norm_inv`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (5): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.PairwiseDisjoint.mono`, `Set.mem_image_of_mem`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (68): `AbsolutelyContinuousOnInterval.ae_differentiableAt`, `AbsolutelyContinuousOnInterval.congr`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.intervalIntegrable`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.add`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.trans`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzWith.comp_absolutelyContinuousOnInterval`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `absolutelyContinuousOnInterval_iff`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_ae_restrict`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `measurableSet_Ioo`, `measurableSet_uIoc`
- Mathlib.Order (48): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.mem_uIoc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `csSup_le`, `le_antisymm`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `lt_trans`, `max_def`, `max_eq_left`, `max_eq_right`, `max_le`, `min_def`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `subset_rfl`, `sup_of_le_left`
- Mathlib.Topology (68): `Continuous.abs`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.div`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.of_isClosed_subset`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.closure_ball_subset_closedBall`, `Metric.eventually_nhds_iff_ball`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.continuous`, `UniformContinuous.sub`, `UniformContinuousOn.continuousOn`, `continuousOn_const`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `dist_nonneg`, `dist_self`, `dist_triangle`, `eventually_mem_nhdsWithin`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_le_nhds`, `nhdsWithin_univ`, `tendsto_const_nhds`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_id`

The proof also uses 665 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
