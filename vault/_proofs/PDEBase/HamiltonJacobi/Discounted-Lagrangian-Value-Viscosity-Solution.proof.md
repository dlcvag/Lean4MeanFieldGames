---
note: "Discounted-Lagrangian-Value-Viscosity-Solution"
lean_digest: "sha256:3540a9fff2fee33dfb154e24e3c0e026f2271e3ac0f5976053ed5230011d4c64"
---

<!-- generated:start -->
# Proof of The discounted Lagrangian value function is a viscosity solution of the static equation

The record of the Lean proof of [[Discounted-Lagrangian-Value-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`
- `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySubsolution`, in `PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`
- `PDEBase.HamiltonJacobi.discountedLagrangianValue_isStaticViscositySupersolution`, in `PDEBase.HamiltonJacobi.DiscountedLagrangianViscosity`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Discounted-Lagrangian-Value]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Discounted-Lagrangian-Value-Bounds]]
- [[Discounted-Lagrangian-Value-DPP]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]
- [[Discounted-Lagrangian-Value-Lipschitz]]
- [[Static-Viscosity-Test-Function-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (64): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_nonneg`, `abs_of_nonneg`, `abs_one`, `abs_pos`, `add_apply`, `add_le_add`, `add_neg_cancel`, `add_nonneg`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_zero`, `div_eq_mul_inv`, `div_lt_div_iff₀`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `inv_neg`, `le_abs_self`, `le_div_iff₀`, `lt_add_of_pos_right`, `lt_div_iff₀`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_le_abs`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `nonneg_of_mul_nonneg_left`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_apply`, `smul_eq_mul`, `sub_add_sub_cancel`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (63): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `ConvexOn.continuousOn`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.mul`, `InnerProductSpace.toDual_symm_apply`, `IsBoundedBilinearMap.continuous`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `PiLp.ext`, `Prod.norm_def`, `Real.contDiff_exp`, `Real.continuous_exp`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `dist_eq_norm`, `dist_zero_right`, `enorm_ne_top`, `fderiv_add_const`, `hasDerivAt_id`, `inner_gradient_left`, `inner_neg_right`, `inner_zero_left`, `inner_zero_right`, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`, `isBoundedBilinearMap_apply`, `mem_ball_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (58): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.add`, `IntervalIntegrable.congr`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.neg`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_pos`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm`, `measurableSet_Ioc`, `measurableSet_Ioi`
- Mathlib.Order (39): `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioi_self`, `Set.left_mem_Icc`, `Set.uIcc_of_le`, `ciSup_le`, `exists_lt_of_csInf_lt`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (38): `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `ContinuousOn.add`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuousOn_const`, `continuousOn_id`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_nonneg`, `dist_self`, `isOpen_univ`

The proof also uses 550 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
