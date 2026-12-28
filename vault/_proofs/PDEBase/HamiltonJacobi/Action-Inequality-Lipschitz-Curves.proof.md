---
note: "Action-Inequality-Lipschitz-Curves"
lean_digest: "sha256:df635d6fde778b0f6003aa76863afc69e11ef09fff39857f19752f1becf9b3fd"
---

<!-- generated:start -->
# Proof of Action inequality along Lipschitz curves for Lipschitz subsolutions of the cell problem

The record of the Lean proof of [[Action-Inequality-Lipschitz-Curves]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.action_inequality_of_isStaticViscositySubsolution`, in `PDEBase.HamiltonJacobi.ActionInequality`
- `PDEBase.HamiltonJacobi.intervalIntegrable_lagrangian_comp_lipschitz`, in `PDEBase.HamiltonJacobi.ActionInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Superdifferential-Within]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Lipschitz-Weak-Gradient]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (54): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_inv`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_mul`, `add_smul`, `add_zero`, `div_lt_iff₀`, `div_one`, `div_pos`, `exists_nat_gt`, `half_lt_self`, `half_pos`, `inv_nonneg`, `ite_mul`, `le_div_iff₀`, `map_zero`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_one_div`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (65): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.lipschitzWith`, `ContinuousLinearMap.opNorm_le_bound`, `ConvexOn.continuousOn`, `ConvexOn.map_integral_le`, `Differentiable.differentiableAt`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv_eq`, `Filter.Tendsto.norm`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.add`, `HasDerivAt.deriv`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LipschitzOnWith.add`, `LipschitzWith.ae_differentiableAt`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.single_apply`, `Real.norm_eq_abs`, `abs_real_inner_le_norm`, `aestronglyMeasurable_deriv`, `contDiff_const`, `contDiff_id`, `convex_univ`, `dist_eq_norm`, `dist_self_sub_left`, `dist_zero_right`, `enorm_ne_top`, `gradient.eq_1`, `hasDerivAt_iff_tendsto_slope_zero`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_add_left`, `inner_sub_right`, `mem_ball_zero_iff`, `norm_add_le`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `real_inner_le_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (4): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `NNReal.coe_nonneg`
- Mathlib.Data (4): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (60): `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.add`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioc_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `Real.volume_Ioc`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_ae_restrict`, `measurableSet_Ioc`
- Mathlib.Order (35): `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (63): `Continuous.abs`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `Filter.Tendsto.add`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `IsCompact.of_isClosed_subset`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.weaken`, `LipschitzWith.comp_lipschitzOnWith`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.closure_ball_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.tendsto_atTop`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_nonneg`, `dist_self`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 555 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
