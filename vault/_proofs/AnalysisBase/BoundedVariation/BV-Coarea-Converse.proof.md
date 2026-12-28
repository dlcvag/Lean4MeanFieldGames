---
note: "BV-Coarea-Converse"
lean_digest: "sha256:9ae76ea935bffa71606e2aa04ad728a25bc0d1ab71ac8b3db60bcddeffd90c36"
---

<!-- generated:start -->
# Proof of The converse coarea theorem for BV functions

The record of the Lean proof of [[BV-Coarea-Converse]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_coarea_converse`, in `AnalysisBase.BoundedVariation.Coarea`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_nonneg`, `abs_of_nonpos`, `map_sum`, `map_zero`, `mul_comm`, `mul_one`, `neg_mul`, `neg_neg`, `neg_zero`, `one_mul`, `sub_mul`, `sub_self`, `sub_zero`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (27): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderiv_of_isOpen`, `ContDiffOn.differentiableOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.differentiableAt`, `EuclideanSpace.basisFun_apply`, `HasCompactSupport.exists_bound_of_continuous`, `HasCompactSupport.fderiv_apply`, `OrthonormalBasis.sum_repr`, `Real.enorm_eq_ofReal_abs`, `contDiffOn_const`, `enorm_mul`, `enorm_ne_top`, `enorm_neg`, `enorm_one`, `enorm_zero`, `fderiv_fun_const`, `fderiv_of_notMem_tsupport`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `norm_zero`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (4): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_max`, `ENNReal.ofReal_zero`, `by_contra`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (54): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.indicator`, `Measurable.ite`, `Measurable.mul`, `Measurable.sub`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.lintegral_prod`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ico`, `Real.volume_real_Ico`, `measurableSet_Ico`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_one`, `measurable_snd`, `measure_Ico_lt_top`
- Mathlib.Order (28): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.ne`, `LT.lt.trans_le`, `iSup_le`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_total`, `lt_min`, `max_eq_left`, `max_eq_right`, `max_le`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `not_le`, `not_le_of_gt`, `not_lt`, `not_lt_of_ge`, `sup_of_le_left`
- Mathlib.Topology (13): `Continuous.continuousOn`, `ContinuousOn.continuous_of_tsupport_subset`, `ContinuousOn.mul`, `HasCompactSupport.comp_left`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `IsOpen.mem_nhds`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `image_eq_zero_of_notMem_tsupport`, `tsupport_comp_subset`, `tsupport_mul_subset_right`

The proof also uses 312 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
