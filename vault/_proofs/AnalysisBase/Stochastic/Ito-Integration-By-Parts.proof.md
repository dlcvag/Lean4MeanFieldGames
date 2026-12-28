---
note: "Ito-Integration-By-Parts"
lean_digest: "sha256:d644662379eaa795a35b82a7ad00d13655c7e801499086ed45ef4eb69d7dac51"
---

<!-- generated:start -->
# Proof of Integration by parts for the Itô integral

The record of the Lean proof of [[Ito-Integration-By-Parts]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.itoIntegralW_eq_mul_sub_riemannStieltjes`, in `AnalysisBase.Stochastic.ItoIntegrationByParts`

## Prerequisites

### Used in the statement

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
- [[Filtered-Brownian-Motion]]
- [[Mathlib-Lintegral]]
- [[Ito-Integral-W]]

### Used only in the proof

- [[Notation]]
- [[Ito-Class-W]]
- [[Ito-Integral]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-W-Approximation]]
- [[Ito-Integral-W-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (68): `Even.pow_nonneg`, `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single_of_mem`, `Finset.sum_le_sum`, `Finset.sum_range_sub`, `Finset.sum_sub_distrib`, `Finsupp.sum.eq_1`, `Finsupp.sum_finsetSum_index`, `Finsupp.sum_single_index`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_one`, `abs_sub_comm`, `add_div`, `add_le_add`, `add_mul`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_pos`, `even_two_mul`, `exists_nat_ge`, `half_pos`, `le_abs_self`, `le_div_iff₀`, `le_self_add`, `mul_comm`, `mul_div_cancel_left₀`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `nonpos_iff_eq_zero`, `one_mul`, `one_pos`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq_abs`, `sq_le_sq`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_mul`, `sub_nonneg`, `sub_self`, `sub_zero`, `tsub_le_iff_left`, `zero_add`, `zero_div`, `zero_le`, `zero_pow`
- Mathlib.Analysis (4): `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `tendsto_const_div_atTop_nhds_zero_nat`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (21): `ENNReal.lt_iff_exists_real_btwn`, `ENNReal.mul_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `NNReal.coe_le_coe`, `NNReal.coe_sub`, `Real.coe_toNNReal`, `Real.lt_toNNReal_iff_coe_lt`, `Real.toNNReal_coe`, `Real.toNNReal_le_toNNReal`, `Real.toNNReal_pos`
- Mathlib.Data (31): `Finset.card_pos`, `Finset.le_max'`, `Finset.le_sup`, `Finset.max'_le`, `Finset.mem_coe`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_range`, `Finset.mem_union`, `Finset.mem_union_right`, `Finset.min'_le`, `Finset.orderEmbOfFin_last`, `Finset.orderEmbOfFin_mem`, `Finset.orderEmbOfFin_zero`, `Finset.range_orderEmbOfFin`, `Finset.sup_le`, `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_succ`, `Nat.cast_zero`, `Nat.find_min`, `Nat.find_spec`, `Nat.mono_cast`, `Nat.one_div_pos_of_nat`, `Set.image_singleton`, `Set.mem_empty_iff_false`, `Set.mem_union`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (69): `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.pow_const`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ENNReal.measurable_ofReal`, `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.indicator`, `Measurable.lintegral_prod_left`, `Measurable.lintegral_prod_left'`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.of_uncurry_right`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.empty`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Measure.restrict_apply_le`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_zero`, `MeasureTheory.measureReal_def`, `MeasureTheory.measureReal_empty`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_union_le`, `MeasureTheory.tendstoInMeasure_iff_dist`, `MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`, `Real.volume_singleton`, `StieltjesFunction.measure_Ioc`, `StieltjesFunction.mono`, `intervalIntegrable_const`, `intervalIntegral.integral_const'`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le`, `intervalIntegral.sum_integral_adjacent_intervals`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_Ico`, `measurableSet_le`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_one`, `measurable_prodMk_right`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (52): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.eventually_all_finset`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `OrderEmbedding.monotone`, `Set.Ico_subset_Icc_self`, `Set.Ioc_eq_empty`, `StrictMono.tendsto_atTop`, `inf_of_le_left`, `le_antisymm`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_irrefl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `max_eq_right`, `max_le`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_min`, `min_le_min_right`, `min_le_right`, `min_self`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Probability (4): `MeasureTheory.Filtration.le`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (31): `BoundedVariationOn.continuousWithinAt_variationOnFromTo_iff`, `BoundedVariationOn.locallyBoundedVariationOn`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.continuousWithinAt`, `Continuous.max`, `Continuous.min`, `ContinuousOn.comp_continuous`, `ContinuousOn.sub`, `ENNReal.tendsto_nhds_zero`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.eventually_le_const`, `Filter.Tendsto.sub`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.tendsto_atTop`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuousOn_iff_le`, `NNReal.dist_eq`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `continuous_real_toNNReal`, `dist_triangle_left`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `tendsto_order`, `variationOnFromTo.monotoneOn`, `variationOnFromTo.sub_self_monotoneOn`

The proof also uses 592 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
