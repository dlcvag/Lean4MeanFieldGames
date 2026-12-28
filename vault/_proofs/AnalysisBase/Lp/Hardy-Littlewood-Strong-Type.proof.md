---
note: "Hardy-Littlewood-Strong-Type"
lean_digest: "sha256:53e782b6fd5ce0160951c9550635c7627a3eeec9e1943edadd761ce52bd75aeb"
---

<!-- generated:start -->
# Proof of Hardy–Littlewood strong (p, p) maximal inequality, qualitative form

The record of the Lean proof of [[Hardy-Littlewood-Strong-Type]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hardy_littlewood_strong_type`, in `AnalysisBase.Lp.MaximalFunction`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_le_add`, `add_zero`, `div_nonneg`, `div_one`, `div_pos`, `eq_zero_or_pos`, `inv_pos_of_pos`, `lt_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_left`, `mul_le_mul_right`, `mul_ne_zero`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pow`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `pos_iff_ne_zero`, `pow_pos`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_add`, `zero_le`, `zero_le_one`, `zero_le_two`, `zero_lt_one`, `zero_lt_two`
- Mathlib.Analysis (24): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_le_rpow_of_exponent_le`, `ENNReal.rpow_one`, `ENNReal.top_rpow_of_pos`, `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, `Real.div_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_one_add'`, `Real.rpow_pos_of_pos`, `enorm_eq_self`, `enorm_lt_top`, `enorm_zero`, `finrank_euclideanSpace`, `interior_closedBall`, `norm_add_le`, `norm_nonneg`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (38): `ENNReal.add_lt_top`, `ENNReal.div_eq_inv_mul`, `ENNReal.div_ne_top`, `ENNReal.iSup_mul`, `ENNReal.iSup_natCast`, `ENNReal.inv_eq_top`, `ENNReal.inv_mul_cancel`, `ENNReal.inv_mul_le_one`, `ENNReal.inv_top`, `ENNReal.inv_zero`, `ENNReal.le_div_iff_mul_le`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_lt_mul_left`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.mul_right_inj`, `ENNReal.mul_top`, `ENNReal.natCast_lt_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_toReal`, `ENNReal.one_lt_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.top_mul`
- Mathlib.Data (7): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.ext`, `Set.mem_empty_iff_false`, `Subtype.coe_ne_coe`
- Mathlib.MeasureTheory (60): `AEMeasurable.div_const`, `AEMeasurable.ennreal_toReal`, `AEMeasurable.enorm`, `AEMeasurable.mono_ac`, `AEMeasurable.nullMeasurable`, `AEMeasurable.restrict`, `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.iSup`, `Measurable.indicator`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.indicator₀`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Measure.addHaar_closedBall_center`, `MeasureTheory.Measure.addHaar_closedBall_mul`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_iUnion`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_indicator₀`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul_non_measurable₀`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.mem_ae_iff`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_mono_ae'`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply₀`, `Metric.measure_closedBall_pos`, `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`, `essSup_le_of_ae_le`, `measurableSet_Iic`, `measurableSet_Ioi`, `measurableSet_closedBall`, `measurableSet_le`, `measurable_const`, `measurable_snd`
- Mathlib.Order (30): `Filter.Eventually.of_forall`, `Filter.eventually_iff`, `Filter.isCobounded_le_of_bot`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_Ioi`, `Set.mem_iUnion`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_top`, `lt_iSup_iff`, `lt_irrefl`, `lt_of_le_of_lt`, `lt_top_iff_ne_top`, `lt_trans`, `ne_of_gt`, `not_le`, `not_lt`, `not_lt_of_ge`
- Mathlib.Topology (10): `Continuous.comp`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Set.PairwiseDisjoint.countable_of_nonempty_interior`, `continuous_dist`, `continuous_swap`, `tsum_congr`

The proof also uses 432 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
