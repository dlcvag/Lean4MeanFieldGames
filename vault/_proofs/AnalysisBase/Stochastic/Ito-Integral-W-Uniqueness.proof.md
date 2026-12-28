---
note: "Ito-Integral-W-Uniqueness"
lean_digest: "sha256:96effd3369f1f40276c2ab9878832c59029bfebb3bb7d04939c967f844b5f8bc"
---

<!-- generated:start -->
# Proof of The limit in probability depends only on the process

The record of the Lean proof of [[Ito-Integral-W-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.ae_eq_of_tendstoInMeasure_elementaryIntegral`, in `AnalysisBase.Stochastic.ItoIntegralWUnique`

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

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Step-Probability-Estimate]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Even.pow_nonneg`, `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.sum_Ico_succ_top`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_ite_mem`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Finsupp.sum.eq_1`, `Finsupp.sum_sub_index`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.smul_apply`, `Pi.sub_apply`, `Set.indicator_nonneg`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.indicator_union_of_disjoint`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_pos`, `abs_zero`, `add_le_add`, `div_pos`, `even_two_mul`, `exists_nat_one_div_lt`, `ite_mul`, `map_sub`, `mul_ite`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `nonpos_iff_eq_zero`, `one_mul`, `smul_eq_mul`, `sq_nonneg`, `sub_mul`, `sub_ne_zero`, `sub_nonneg`, `sub_self`, `zero_add`, `zero_div`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (1): `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (11): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff'`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_zero`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`, `if_congr`
- Mathlib.Data (17): `Finset.card_pos`, `Finset.inter_eq_right`, `Finset.mem_biUnion`, `Finset.mem_coe`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_range`, `Finset.mem_singleton`, `Finset.orderEmbOfFin_mem`, `Finset.range_orderEmbOfFin`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.le_induction`, `Nat.one_div_pos_of_nat`, `Set.ext`, `Set.mem_union`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (34): `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.pow_const`, `AEMeasurable.sub`, `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.const_mul`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul_const`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ae_iff`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_iUnion_null_iff`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_le`, `MeasureTheory.tendstoInMeasure_iff_dist`, `Real.volume_Ico`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_const`, `measurable_one`
- Mathlib.Order (30): `Eq.le`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `Finset.Ico_eq_empty_of_le`, `Finset.mem_Ico`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans_le`, `OrderEmbedding.monotone`, `Set.Ico_disjoint_Ico_same`, `Set.Ico_eq_empty`, `Set.Ico_union_Ico_eq_Ico`, `Set.mem_iUnion`, `le_antisymm`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_irrefl`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `max_eq_left`, `max_eq_right`, `max_le`, `not_le`, `not_lt`
- Mathlib.Probability (1): `MeasureTheory.Filtration.mono`
- Mathlib.Topology (5): `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.div_const`, `ge_of_tendsto'`, `tendsto_const_nhds`

The proof also uses 459 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
