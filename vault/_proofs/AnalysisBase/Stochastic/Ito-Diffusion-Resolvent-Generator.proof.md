---
note: "Ito-Diffusion-Resolvent-Generator"
lean_digest: "sha256:f939b5240723f68af604cb1c9c85e70a59fa212cbfd203c1044dd209a639e0e2"
---

<!-- generated:start -->
# Proof of The resolvent and the generator of an Itô diffusion are inverse

The record of the Lean proof of [[Ito-Diffusion-Resolvent-Generator]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.continuous_diffusionResolvent`, in `AnalysisBase.Stochastic.DiffusionResolvent`
- `AnalysisBase.Stochastic.diffusionResolvent_mul_sub_diffusionOperator`, in `AnalysisBase.Stochastic.DiffusionResolvent`
- `AnalysisBase.Stochastic.hasGeneratorAt_diffusionResolvent`, in `AnalysisBase.Stochastic.DiffusionResolvent`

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
- [[Ito-Diffusion-Resolvent]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class-W]]
- [[Ito-Integral]]

## Theorems used in the proof

- [[Ito-Integral-W-Properties]]
- [[Ito-Diffusion-Homogeneity]]
- [[Kolmogorov-Backward-Equation]]
- [[Ito-Diffusion-Feller-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Even.neg_pow`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero`, `Finset.sum_nonneg`, `abs_mul`, `abs_of_pos`, `abs_sub`, `add_comm`, `add_le_add`, `add_sub_cancel_left`, `add_zero`, `inv_mul_eq_div`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `lt_add_iff_pos_left`, `map_zero`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_one`, `neg_div_neg_eq`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `sq_nonneg`, `sub_zero`, `zero_apply`, `zero_div`, `zero_le`, `zero_sub`
- Mathlib.Analysis (35): `ContDiff.clm_apply`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.fderiv_right`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `Continuous.rexp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.exp`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasDerivWithinAt.hasDerivAt`, `HasStrictDerivAt.hasDerivAt`, `PiLp.ext`, `Real.abs_exp`, `Real.abs_le_sqrt`, `Real.exp_add`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.sqrt_nonneg`, `Real.tendsto_exp_atBot`, `contDiff_const`, `dist_eq_norm`, `fderiv_of_notMem_tsupport`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope`, `integral_exp_mul_Ioi`, `norm_mul`, `norm_neg`, `norm_nonneg`, `squeeze_zero_norm`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (6): `NNReal.coe_ne_zero`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.toNNReal_add`, `Real.toNNReal_coe`, `Real.toNNReal_zero`
- Mathlib.Data (6): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_subset_left`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.MeasureTheory (61): `Continuous.aestronglyMeasurable`, `Continuous.integral_hasStrictDerivAt`, `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.exp`, `Measurable.mul`, `Measurable.prodMk`, `Measurable.snd`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.comp_snd`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.continuous_of_dominated`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_condExp`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.measurable_uncurry_of_continuous_of_measurable`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono_null`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.norm_integral_le_of_norm_le_const`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.tendstoInMeasure_ae_unique`, `Real.volume_singleton`, `aemeasurable_zero_measure`, `comap_measurable`, `exp_neg_integrableOn_Ioi`, `intervalIntegral.integral_interval_add_Ioi`, `intervalIntegral.integral_same`, `measurableSet_Ici`, `measurableSet_Ioi`, `measurable_fst`, `measurable_id'`, `measurable_prodMk_left`, `measurable_real_toNNReal`, `measurable_snd`
- Mathlib.Order (18): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.const_mul_atTop_of_neg`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_self`, `Set.mem_Ici`, `Set.mem_Ioi`, `le_rfl`, `not_le`
- Mathlib.Probability (3): `MeasureTheory.Filtration.le`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (29): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousWithinAt`, `Continuous.div_const`, `Continuous.fun_neg`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousOn.mono`, `Filter.Tendsto.mul_const`, `HasCompactSupport.intro`, `HasCompactSupport.isCompact`, `Ici_mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le'`, `NNReal.continuous_coe`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_id'`, `continuous_mul`, `continuous_real_toNNReal`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_nhdsWithin_iff`

The proof also uses 427 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
