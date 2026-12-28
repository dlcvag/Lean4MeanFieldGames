---
note: "Norm-Potential-Corrector-Uniqueness"
lean_digest: "sha256:7df494f53a3b749ed3082bd2460846f47982da123c5c33ea40062faaf5a6cb6d"
---

<!-- generated:start -->
# Proof of Uniqueness of correctors for |p| - V in dimension one when |p| is at least the mean of V

The record of the Lean proof of [[Norm-Potential-Corrector-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cell_1d_deriv_eq_of_ge_mean`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`
- `PDEBase.HamiltonJacobi.cell_1d_unique_up_to_const_of_ge_mean`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`
- `PDEBase.HamiltonJacobi.cell_1d_primitive_isSolution_of_ge_mean`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimUniqueness`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Solution-Consistency]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Function.Periodic.int_mul`, `Function.support_mul_subset_right`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Real.ringHom_apply`, `abs_neg`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `add_zero`, `div_pos`, `ite_mul`, `le_abs_self`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_one`, `neg_add`, `neg_add_cancel`, `neg_eq_zero`, `neg_neg`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (53): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.lipschitzWith_of_hasCompactSupport`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `Differentiable.differentiableAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.lineDeriv_eq_fderiv`, `HasDerivAt.comp`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LipschitzWith.ae_differentiableAt`, `LipschitzWith.integral_lineDeriv_mul_eq`, `LipschitzWith.locallyIntegrable_lineDeriv`, `PiLp.proj_apply`, `PiLp.single_apply`, `PiLp.single_eq_same`, `contDiffOn_const`, `contDiff_const`, `contDiff_neg`, `contDiff_one_iff_deriv`, `deriv_comp_add_const`, `enorm_ne_top`, `hasDerivAt_neg`, `inner_neg_left`, `inner_neg_right`, `is_const_of_deriv_eq_zero`, `norm_mul`, `norm_neg`, `norm_nonneg`, `tsupport_deriv_subset`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (12): `Finset.univ_unique`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.ext`, `Set.mem_image`, `Set.mem_univ`, `Set.union_subset`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (75): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.abs`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrable.congr`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iUnion_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioc`, `Real.volume_Ioo`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_neg`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (35): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioc`, `Set.mem_Ioo`, `Set.mem_iUnion`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_min`, `lt_of_not_ge`, `lt_trichotomy`, `min_le_left`, `min_le_right`, `not_le`
- Mathlib.Topology (39): `Continuous.comp`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `ContinuousOn.mono`, `Filter.Tendsto.add`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_const`, `continuous_id`, `dist_neg_neg`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 437 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
