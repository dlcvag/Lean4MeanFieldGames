---
note: "Ito-Integral-W-Convergence"
lean_digest: "sha256:a98e3e28e53ca4560936a961744e7cb6b10b6351632b4338c00079b757f4ba10"
---

<!-- generated:start -->
# Proof of The integrals of approximating elementary processes converge in probability

The record of the Lean proof of [[Ito-Integral-W-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_tendstoInMeasure_elementaryIntegral`, in `AnalysisBase.Stochastic.ItoIntegralWConvergence`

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

- [[Completeness-Convergence-In-Measure]]
- [[Elementary-Ito-Isometry]]
- [[Ito-Step-Probability-Estimate]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (45): `Even.pow_nonneg`, `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.sum_Ico_succ_top`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_ite_mem`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Finsupp.sum.eq_1`, `Finsupp.sum_sub_index`, `Pi.smul_apply`, `Pi.sub_apply`, `Set.indicator_nonneg`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.indicator_union_of_disjoint`, `abs_mul`, `abs_nonneg`, `abs_zero`, `add_le_add`, `add_zero`, `div_pos`, `even_two_mul`, `ite_mul`, `map_sub`, `mul_div_cancel_left₀`, `mul_ite`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_pos`, `one_mul`, `pow_ne_zero`, `pow_pos`, `smul_eq_mul`, `sq_nonneg`, `sub_mul`, `sub_nonneg`, `sub_self`, `zero_le_one`, `zero_pow`
- Mathlib.Basic (15): `ENNReal.add_halves`, `ENNReal.half_le_self`, `ENNReal.half_pos`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff'`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_pos`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`, `if_congr`
- Mathlib.Data (15): `Finset.card_pos`, `Finset.inter_eq_right`, `Finset.mem_biUnion`, `Finset.mem_coe`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_range`, `Finset.mem_singleton`, `Finset.orderEmbOfFin_mem`, `Finset.range_orderEmbOfFin`, `Nat.cast_zero`, `Nat.le_induction`, `Set.ext`, `Set.mem_union`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (36): `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.pow_const`, `AEMeasurable.sub`, `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`, `Real.volume_Ico`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_const`, `measurable_fst`, `measurable_one`, `measurable_prodMk_right`, `measurable_snd`
- Mathlib.Order (35): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.prod_atTop_atTop_eq`, `Filter.tendsto_fst`, `Filter.tendsto_snd`, `Filter.univ_mem'`, `Finset.Ico_eq_empty_of_le`, `Finset.mem_Ico`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `OrderEmbedding.monotone`, `Set.Ico_disjoint_Ico_same`, `Set.Ico_eq_empty`, `Set.Ico_union_Ico_eq_Ico`, `le_antisymm`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_total`, `lt_or_gt_of_ne`, `lt_top_iff_ne_top`, `max_eq_left`, `max_eq_right`, `max_le`, `not_le`, `not_lt`
- Mathlib.Probability (2): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`
- Mathlib.Topology (2): `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.add`

The proof also uses 424 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
