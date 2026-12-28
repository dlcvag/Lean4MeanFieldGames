---
note: "Conjugate-Extended-Integral"
lean_digest: "sha256:d59225a994e697bec18c654d216ce421201dd985660c4de3638877b1b35cc72c"
---

<!-- generated:start -->
# Proof of Fenchel conjugate of an extended integral functional on L^p

The record of the Lean proof of [[Conjugate-Extended-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_extended_integral`, in `AnalysisBase.Convex.IntegralConjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_neg`, `abs_of_nonneg`, `add_le_add_left`, `add_zero`, `exists_nat_ge`, `le_abs_self`, `le_add_self`, `le_self_add`, `neg_eq_zero`, `neg_neg`, `neg_nonneg`, `neg_nonpos`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_nonneg`, `sub_zero`, `top_add`, `zero_add`, `zero_sub`
- Mathlib.Analysis (5): `Continuous.inner`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `enorm_ne_top`, `innerSL_apply_apply`
- Mathlib.Basic (11): `ENNReal.add_lt_top`, `ENNReal.add_ne_top`, `ENNReal.coe_lt_top`, `ENNReal.coe_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_of_nonpos`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_zero`, `eq_or_ne`
- Mathlib.Data (28): `EReal.add_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_ennreal_le_coe_ennreal_iff`, `EReal.coe_ennreal_nonneg`, `EReal.coe_ennreal_top`, `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_toENNReal`, `EReal.coe_toReal`, `EReal.neg_le_neg_iff`, `EReal.neg_top`, `EReal.real_coe_toENNReal`, `EReal.sub_le_sub`, `EReal.toENNReal_bot`, `EReal.toENNReal_coe`, `EReal.toENNReal_le_toENNReal`, `EReal.toENNReal_top`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `Nat.cast_le`, `Nat.cast_zero`, `Set.inter_subset_left`, `Set.piecewise_eq_of_mem`, `Set.piecewise_eq_of_notMem`
- Mathlib.MeasureTheory (78): `AEMeasurable.add`, `AEMeasurable.ae_eq_mk`, `AEMeasurable.congr`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.iSup`, `AEMeasurable.measurable_mk`, `Continuous.measurable`, `ContinuousLinearMap.coeFn_holder`, `ContinuousLinearMap.lpPairing_eq_integral`, `ENNReal.measurable_ofReal`, `ENNReal.measurable_toReal`, `Finset.aestronglyMeasurable_fun_sum`, `Measurable.abs`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.ite`, `Measurable.max`, `Measurable.sub`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.inner`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.piecewise`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.congr_fun_ae`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.piecewise`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.inner`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eventually_mem_spanningSets`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, `MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_iSup`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.measurableSet_spanningSets`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_spanningSets_lt_top`, `MeasureTheory.memLp_indicator_const`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.spanningSets_mono`, `MeasureTheory.stronglyMeasurable_const`, `aestronglyMeasurable_of_tendsto_ae`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (35): `Eq.trans_le`, `Filter.Eventually.and`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.comp`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.not_ge`, `Ne.lt_top`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_top`, `lt_irrefl`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `max_eq_left`, `max_eq_right`, `max_le`, `max_le_max`, `monotone_nat_of_le_succ`, `ne_bot_of_le_ne_bot`, `ne_top_of_le_ne_top`, `top_le_iff`
- Mathlib.Topology (10): `Continuous.comp`, `Continuous.sub`, `Continuous.tendsto`, `EReal.continuous_toENNReal`, `IsClosed.closure_subset_iff`, `TopologicalSpace.denseRange_denseSeq`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_id`, `isClosed_le`

The proof also uses 345 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
