---
note: "Cauchy-Value-Viscosity-Solution"
lean_digest: "sha256:40585043d23cfbcf7a16745e459c8f70776cfffe4a362e3c6873f5c76a23872a"
---

<!-- generated:start -->
# Proof of The value function of the Cauchy problem satisfies the viscosity inequalities (continuity not included)

The record of the Lean proof of [[Cauchy-Value-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cauchyValue_isViscositySolution`, in `PDEBase.HamiltonJacobi.CauchyValueViscosity`
- `PDEBase.HamiltonJacobi.cauchyValue_isViscositySubsolution`, in `PDEBase.HamiltonJacobi.CauchyValueViscosity`
- `PDEBase.HamiltonJacobi.cauchyValue_isViscositySupersolution`, in `PDEBase.HamiltonJacobi.CauchyValueViscosity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Cauchy-Value-DPP]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (64): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `abs_le`, `abs_lt`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonpos`, `abs_one`, `abs_pos`, `abs_sub`, `add_assoc`, `add_le_add`, `add_neg_cancel_comm`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_add_left_eq_sub`, `add_zero`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `half_pos`, `le_abs_self`, `le_div_iff₀`, `lt_add_of_pos_right`, `map_add`, `map_neg`, `map_sub`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg_one`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_abs_le`, `neg_eq_zero`, `neg_le_abs`, `neg_le_neg`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `nonneg_of_mul_nonneg_right`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_eq_mul`, `sub_add_sub_cancel`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg_of_le`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (42): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `ConvexOn.continuousOn`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.continuousAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp_hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `IsBoundedBilinearMap.continuous`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `PiLp.ext`, `Prod.norm_def`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `inner_zero_left`, `inner_zero_right`, `isBoundedBilinearMap_apply`, `mem_ball_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (42): `Continuous.comp_aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.add`, `IntervalIntegrable.congr`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_le_integral`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm`, `measurableSet_Ioc`
- Mathlib.Order (42): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciSup_le`, `csInf_le`, `exists_lt_of_csInf_lt`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_max_of_lt_left`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (47): `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousOn.add`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `Filter.Tendsto.neg`, `Iio_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuousOn_const`, `continuousOn_id`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_nonneg`, `dist_self`, `isOpen_Ioi`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 522 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
