---
note: "Discounted-Value-Viscosity-Solution"
lean_digest: "sha256:83c051e2d43e4ff9c33e7fd6ff76c8207a660e57c6dec02430b93e279afd79a5"
---

<!-- generated:start -->
# Proof of The discounted value function is a viscosity solution of the static equation

The record of the Lean proof of [[Discounted-Value-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.discountedValue_isStaticViscositySolution`, in `PDEBase.Control.DiscountedViscosity`
- `PDEBase.Control.uniformContinuous_discountedValue`, in `PDEBase.Control.DiscountedViscosity`

## Prerequisites

### Used in the statement

- [[Control-Hamiltonian]]
- [[Controlled-Trajectory]]
- [[Mathlib-Integral]]
- [[Discounted-Value-Function]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Controlled-ODE-Trajectory-Estimates]]
- [[Controlled-ODE-Existence-Uniqueness]]
- [[Discounted-Value-Regularity]]
- [[Discounted-Value-DPP]]
- [[Control-Hamiltonian-Properties]]
- [[Static-Viscosity-Test-Function-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_sub_cancel`, `add_zero`, `div_eq_mul_inv`, `div_lt_div_iff₀`, `div_one`, `div_pos`, `half_pos`, `inv_neg`, `le_abs_self`, `lt_div_iff₀'`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `nonneg_of_mul_nonneg_left`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_div`
- Mathlib.Analysis (46): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiffOn.exists_lipschitzOnWith`, `ContinuousOn.inner`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.div_const`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasFDerivAt.comp_hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.continuous`, `PiLp.ext`, `Real.contDiff_exp`, `Real.continuous_exp`, `Real.exp_le_exp`, `Real.exp_le_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_exp`, `Real.norm_eq_abs`, `Real.tendsto_exp_atBot`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `convex_closedBall`, `dist_eq_norm`, `enorm_ne_top`, `fderiv_add_const`, `gradient.congr_simp`, `hasDerivAt_id`, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`, `norm_nonneg`, `norm_sub_rev`, `real_inner_comm`
- Mathlib.Basic (2): `ENNReal.toReal_ofReal`, `Real.coe_toNNReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (62): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `AbsolutelyContinuousOnInterval.fun_mul`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.congr`, `IntervalIntegrable.congr_ae`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzOnWith.comp_absolutelyContinuousOnInterval`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_empty`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_union`, `Real.volume_Ioc`, `integrableOn_Ici_iff_integrableOn_Ioi`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_pos`, `intervalIntegral.integral_same`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ici`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurableSet_uIoc`, `measurable_const`
- Mathlib.Order (38): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.const_mul_atTop_of_neg`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Ici_self`, `Set.Ioc_disjoint_Ioi_same`, `Set.Ioc_eq_empty`, `Set.Ioc_union_Ioi_eq_Ioi`, `Set.Ioi_subset_Ici_self`, `Set.left_mem_Icc`, `Set.mem_Ici`, `Set.mem_Ioi`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciSup_le`, `csInf_le`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (29): `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `ContinuousWithinAt.eq_1`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_const`, `Filter.Tendsto.neg`, `IsOpen.mem_nhds`, `LipschitzOnWith.of_dist_le_mul`, `Metric.continuous_iff`, `Metric.eventually_nhds_iff`, `Metric.mem_closedBall`, `Metric.tendsto_atTop`, `Metric.tendsto_nhdsWithin_nhds`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `UniformContinuous.continuous`, `continuous_const`, `continuous_id`, `isOpen_Ioi`, `isOpen_univ`

The proof also uses 484 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
