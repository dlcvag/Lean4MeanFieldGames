---
note: "Eikonal-Potential-Maximal-Solution-Formula"
lean_digest: "sha256:2f4f306dd20af716dbccaa981531b74ca2f198eab63f300e4aae113a1c3ee2fc"
---

<!-- generated:start -->
# Proof of Action formula for the maximal solution of $\lvert Du\rvert = V(x)$ pointed at $0$

The record of the Lean proof of [[Eikonal-Potential-Maximal-Solution-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.maximalSubsolution_norm_sub_isGLB_pathActionSet`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Admissible-Subsolution-Levels]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Path-Action-Set]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Subdifferential-Within]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Lipschitz-Weak-Gradient]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]
- [[Norm-Minus-Potential-Maximal-Subsolution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (89): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_max_sub_max_le_max`, `abs_min_sub_min_le_max`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_comm`, `add_lt_add`, `add_mul`, `add_nonneg`, `add_pos'`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `conj_trivial`, `div_le_iff₀`, `div_lt_div_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `div_self`, `half_lt_self`, `half_pos`, `inv_mul_cancel₀`, `inv_mul_lt_iff₀`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_zero`, `mul_comm`, `mul_div_assoc'`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_eq_mul`, `smul_smul`, `sq_abs`, `sq_le_sq₀`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `two_pos`, `zero_add`, `zero_apply`, `zero_div`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (76): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `ConvexOn.continuousOn`, `ConvexOn.map_integral_le`, `ConvexOn.pow`, `Differentiable.differentiableAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.deriv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.div_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LipschitzWith.ae_differentiableAt`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `abs_norm_sub_norm_le`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `convexOn_univ_norm`, `convex_univ`, `deriv_const'`, `differentiableAt_euclidean`, `dist_eq_norm`, `dist_self_sub_left`, `dist_zero_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_sub_sq_real`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_norm_cobounded_atTop`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (5): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.PairwiseDisjoint.mono`, `Set.ext`, `Set.mem_image_of_mem`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (70): `AbsolutelyContinuousOnInterval.ae_differentiableAt`, `AbsolutelyContinuousOnInterval.congr`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.add`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.sub`, `IntervalIntegrable.trans`, `IsOpen.measure_pos`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzWith.comp_absolutelyContinuousOnInterval`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_mono_null`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `absolutelyContinuousOnInterval_iff`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_ae_restrict`, `intervalIntegral.integral_mono_on`, `measurableSet_Ioo`, `measurableSet_uIoc`
- Mathlib.Order (56): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.Ici_mem_atTop`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.mem_uIoc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciInf_le`, `ciSup_le`, `csInf_le`, `csSup_le`, `exists_lt_of_csInf_lt`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_def`, `max_eq_left`, `max_eq_right`, `max_le`, `min_def`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `subset_rfl`, `sup_of_le_left`
- Mathlib.Topology (71): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `Ioo_mem_nhdsGT`, `IsCompact.of_isClosed_subset`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.closure_ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.sub`, `UniformContinuousOn.continuousOn`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `dist_nonneg`, `dist_self`, `dist_triangle`, `eventually_mem_nhdsWithin`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_le_nhds`, `nhdsWithin_univ`, `tendsto_const_nhds`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_id`

The proof also uses 703 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
