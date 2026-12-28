---
note: "Kolmogorov-Backward-Equation"
lean_digest: "sha256:98bd1a6387b1ce6e94f69aa3b2d22d703a641ca60db4ad3d769ff5c62fd0dfe0"
---

<!-- generated:start -->
# Proof of Kolmogorov's backward equation

The record of the Lean proof of [[Kolmogorov-Backward-Equation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.hasDerivWithinAt_integral_comp_of_isItoDiffusion`, in `AnalysisBase.Stochastic.KolmogorovBackward`
- `AnalysisBase.Stochastic.kolmogorov_backward_of_isItoDiffusion`, in `AnalysisBase.Stochastic.KolmogorovBackward`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion-Multidim]]
- [[Mathlib-Lintegral]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Diffusion]]
- [[Mathlib-Integrable]]
- [[Ito-Diffusion-Generator]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[First-Exit-Time]]
- [[Ito-Class-W]]
- [[Ito-Integral]]

## Theorems used in the proof

- [[Ito-Integral-W-Properties]]
- [[Dynkin-Formula]]
- [[Ito-Diffusion-Homogeneity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `Even.neg_pow`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero`, `Finset.sum_nonneg`, `add_eq_right`, `add_sub_cancel_right`, `add_zero`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `map_zero`, `mul_one`, `one_ne_zero`, `one_smul`, `sq_nonneg`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_le`, `zero_sub`
- Mathlib.Analysis (21): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasStrictDerivAt.hasDerivAt`, `PiLp.ext`, `Real.abs_le_sqrt`, `Real.sqrt_nonneg`, `contDiff_const`, `dist_eq_norm`, `fderiv_of_notMem_tsupport`, `hasDerivWithinAt_iff_tendsto_slope`, `norm_nonneg`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (8): `ENNReal.coe_lt_top`, `NNReal.coe_injective`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `NNReal.range_coe`, `Real.coe_toNNReal`, `Real.toNNReal_add`, `Real.toNNReal_coe`
- Mathlib.Data (7): `Finset.mem_univ`, `Nat.cast_one`, `Set.ext`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.MeasureTheory (47): `Continuous.integral_hasStrictDerivAt`, `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.of_uncurry_left`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.integral_map`, `MeasurableEmbedding.map_comap`, `MeasurableEmbedding.restrict_map`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.continuous_of_dominated`, `MeasureTheory.integrable_condExp`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_condExp`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.probReal_univ`, `MeasureTheory.tendstoInMeasure_ae_unique`, `Real.volume_singleton`, `Topology.IsClosedEmbedding.measurableEmbedding`, `aemeasurable_zero_measure`, `comap_measurable`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_swap`, `measure_Icc_lt_top`
- Mathlib.Order (18): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_self`, `Set.mem_Ici`, `Set.mem_Ioi`, `le_rfl`, `lt_of_le_of_lt`, `not_le`
- Mathlib.Probability (4): `MeasureTheory.Filtration.le`, `MeasureTheory.isStoppingTime_const`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (21): `Continuous.add`, `Continuous.comp`, `Continuous.div_const`, `Continuous.mul`, `Continuous.tendsto`, `ContinuousOn.mono`, `HasCompactSupport.intro`, `HasCompactSupport.isCompact`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le'`, `NNReal.continuous_coe`, `NNReal.isClosedEmbedding_coe`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `continuous_real_toNNReal`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_nhdsWithin_iff`

The proof also uses 350 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
