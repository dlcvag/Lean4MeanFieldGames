---
note: "Integral-Lsc-Narrow"
lean_digest: "sha256:12e479770c3862eeb6d430b86d2535b8d6c0c2d43226ba678e1243811a4bd95e"
---

<!-- generated:start -->
# Proof of Narrow lower semicontinuity of integrals of lower semicontinuous functions

The record of the Lean proof of [[Integral-Lsc-Narrow]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Transport.lowerSemicontinuous_integral_narrow`, in `AnalysisBase.Transport.NarrowConvergence`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `CharP.cast_eq_zero`, `Finset.sum_boole`, `Finset.sum_congr`, `Finset.sum_insert`, `Nat.floor_le`, `Nat.lt_floor_add_one`, `Set.indicator_apply`, `add_div`, `add_le_add`, `add_zero`, `div_eq_mul_inv`, `exists_nat_ge`, `inv_pow`, `lt_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_add_cancel`, `neg_eq_zero`, `neg_le`, `neg_neg`, `one_div`, `one_mul`, `pow_ne_zero`, `pow_one`, `pow_pos`, `pow_succ'`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_lt_iff_lt_add`, `sub_pos`, `top_add`, `zero_add`, `zero_le`
- Mathlib.Analysis (1): `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Basic (24): `ENNReal.add_lt_top`, `ENNReal.coe_injective`, `ENNReal.coe_lt_top`, `ENNReal.coe_ne_top`, `ENNReal.div_le_div_right`, `ENNReal.div_le_iff_le_mul`, `ENNReal.lt_div_iff_mul_lt`, `ENNReal.lt_iff_exists_nnreal_btwn`, `ENNReal.mul_div_mul_left`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_of_nonpos`, `ENNReal.ofReal_pow`, `ENNReal.pow_ne_top`, `ENNReal.zero_div`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `eq_or_ne`
- Mathlib.Data (44): `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_ennreal_le_coe_ennreal_iff`, `EReal.coe_ennreal_lt_coe_ennreal_iff`, `EReal.coe_ennreal_nonneg`, `EReal.coe_le_coe_iff`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_toENNReal`, `EReal.neg_le_neg_iff`, `EReal.neg_top`, `EReal.real_coe_toENNReal`, `EReal.toENNReal_bot`, `EReal.toENNReal_coe`, `EReal.toENNReal_le_toENNReal`, `EReal.toENNReal_lt_toENNReal`, `EReal.toENNReal_of_ne_top`, `EReal.toENNReal_top`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `Finset.card_image_of_injective`, `Finset.card_le_card`, `Finset.card_product`, `Finset.card_range`, `Finset.card_univ`, `Finset.eq_empty_or_nonempty`, `Finset.filter_congr`, `Finset.induction_on`, `Finset.le_max'`, `Finset.max'_mem`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_product`, `Finset.mem_range`, `Finset.mem_range_succ_iff`, `Fintype.card_bool`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_ofNat`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (18): `Continuous.measurable`, `Finset.measurable_sum`, `IsOpen.measurableSet`, `LowerSemicontinuous.measurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.indicator`, `MeasurableSet.univ`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_iSup`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `measurable_const`
- Mathlib.Order (27): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le`, `iSup_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_forall_lt`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `lt_iSup_iff`, `lt_irrefl`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `monotone_nat_of_le_succ`, `not_le_of_gt`, `not_top_lt`
- Mathlib.Topology (12): `Continuous.comp_lowerSemicontinuous`, `ENNReal.continuous_const_mul`, `EReal.continuousAt_add`, `EReal.continuous_toENNReal`, `LowerSemicontinuous.add`, `LowerSemicontinuous.add'`, `LowerSemicontinuous.isOpen_preimage`, `continuous_coe_ennreal_ereal`, `gt_mem_nhds`, `lowerSemicontinuous_const`, `lowerSemicontinuous_iSup`, `lowerSemicontinuous_iff_le_liminf`

The proof also uses 412 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
