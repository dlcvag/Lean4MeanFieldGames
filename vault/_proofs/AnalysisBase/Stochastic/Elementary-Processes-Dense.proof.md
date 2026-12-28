---
note: "Elementary-Processes-Dense"
lean_digest: "sha256:ade49a4b5eb735a65150157e62f7f6e93663b3e56d3b4ab961df093a1c1231b6"
---

<!-- generated:start -->
# Proof of The elementary processes are dense in V(S, T)

The record of the Lean proof of [[Elementary-Processes-Dense]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.elementaryClosure_eq_itoClass`, in `AnalysisBase.Stochastic.ItoDensity`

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

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-Closed]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (46): `Finset.sum_congr`, `Finset.sum_eq_single_of_mem`, `Function.Periodic.map_vadd_zmultiples`, `Int.floor_eq_iff`, `Int.floor_eq_zero_iff`, `Int.floor_mono`, `Int.floor_sub_one`, `LinearMap.coe_range`, `Nat.le_ceil`, `Pi.one_apply`, `Set.image_const_sub_Ico`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_zero`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_iff₀`, `div_lt_one`, `div_nonneg`, `div_self`, `le_abs_self`, `le_div_iff₀`, `map_sum`, `neg_abs_le`, `neg_neg_of_pos`, `neg_zero`, `one_le_two`, `one_mul`, `one_pos`, `one_smul`, `pow_le_pow_left₀`, `pow_pos`, `sub_add_cancel`, `sub_add_eq_sub_sub`, `sub_div`, `sub_eq_add_neg`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_le`, `zero_pow`
- Mathlib.Analysis (9): `ENNReal.continuous_rpow_const`, `ENNReal.rpow_mul`, `ENNReal.rpow_natCast`, `ENNReal.rpow_one`, `ENNReal.rpow_two`, `ENNReal.zero_rpow_of_pos`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `enorm_zero`
- Mathlib.Basic (19): `ENNReal.half_lt_self`, `ENNReal.half_pos`, `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.pow_ne_top`, `ENNReal.toReal_lt_of_lt_ofReal`, `ENNReal.toReal_ofNat`, `NNReal.coe_le_coe`, `Real.le_toNNReal_iff_coe_le`, `Real.lt_toNNReal_iff_coe_lt`, `Real.toNNReal_coe`, `Real.toNNReal_le_iff_le_coe`, `Real.toNNReal_le_toNNReal`, `SetLike.mem_coe`
- Mathlib.Data (11): `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.image_singleton`, `Set.mem_prod`, `Set.mem_range_self`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_single`
- Mathlib.MeasureTheory (85): `Continuous.compMeasurePreservingLp`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.div_const`, `Measurable.enorm`, `Measurable.floor`, `Measurable.indicator`, `Measurable.lintegral_prod_right'`, `Measurable.max`, `Measurable.min`, `Measurable.mul_const`, `Measurable.of_uncurry_right`, `Measurable.pow_const`, `Measurable.prodMap`, `Measurable.prodMk`, `Measurable.sub`, `Measurable.sub_const`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.lintegral_map`, `MeasurableEmbedding.map_comap`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.IsAddFundamentalDomain.setLIntegral_eq`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.dist_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_emb`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_zero`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_preimage_add`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence`, `Real.volume_Icc`, `Real.volume_Ico`, `Real.volume_Ioc`, `isAddFundamentalDomain_Ioc`, `measurableEmbedding_subLeft`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_Ico`, `measurableSet_Ioc`, `measurable_coe_nnreal_real`, `measurable_const`, `measurable_from_top`, `measurable_fst`, `measurable_id`, `measurable_real_toNNReal`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (40): `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.sub`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.tendsto_congr`, `Filter.univ_mem'`, `Finset.mem_Icc`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_Ico`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_min`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_max_iff`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_le_iff`, `max_le_max`, `min_eq_right`, `min_le_iff`, `min_le_left`, `min_le_min`, `min_le_right`, `not_le`, `not_lt`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.tendsto`, `ContinuousMap.continuous`, `ENNReal.Tendsto.pow`, `Icc_mem_nhds`, `IsClosed.mem_of_tendsto`, `Metric.eventually_nhds_iff`, `Metric.mem_closure_iff`, `Real.dist_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.topologicalClosure_coe`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_comm`, `gt_mem_nhds`, `tendsto_atTop_of_eventually_const`

The proof also uses 435 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
