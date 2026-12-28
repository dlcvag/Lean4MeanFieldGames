---
note: "Hardy-Littlewood-Weak-Type"
lean_digest: "sha256:db4971265db9967e506305e634cd0c4c36113057fb851453f21273026f8cd840"
---

<!-- generated:start -->
# Proof of Hardy–Littlewood Weak (1, 1) Maximal Inequality

The record of the Lean proof of [[Hardy-Littlewood-Weak-Type]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hardy_littlewood_weak_type`, in `AnalysisBase.Lp.MaximalFunction`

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

- Mathlib.Algebra (18): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `eq_zero_or_pos`, `inv_pos_of_pos`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_ne_zero`, `mul_nonneg`, `mul_one`, `mul_pow`, `neg_neg_of_pos`, `one_pos`, `pos_iff_ne_zero`, `pow_pos`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (7): `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `finrank_euclideanSpace`, `interior_closedBall`
- Mathlib.Basic (14): `ENNReal.div_ne_top`, `ENNReal.inv_mul_cancel`, `ENNReal.inv_top`, `ENNReal.inv_zero`, `ENNReal.le_div_iff_mul_le`, `ENNReal.mul_lt_mul_left`, `ENNReal.mul_ne_top`, `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pow`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`
- Mathlib.Data (7): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.ext`, `Set.mem_empty_iff_false`, `Subtype.coe_ne_coe`
- Mathlib.MeasureTheory (30): `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.iSup`, `Measurable.indicator`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Measure.addHaar_closedBall_center`, `MeasureTheory.Measure.addHaar_closedBall_mul`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_iUnion`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.setLIntegral_le_lintegral`, `Metric.measure_closedBall_pos`, `Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall`, `measurableSet_closedBall`, `measurableSet_le`, `measurable_const`, `measurable_snd`
- Mathlib.Order (17): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `iSup_congr`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_top`, `lt_iSup_iff`, `not_le`, `not_lt`, `not_lt_of_ge`
- Mathlib.Topology (10): `Continuous.comp`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Set.PairwiseDisjoint.countable_of_nonempty_interior`, `continuous_dist`, `continuous_swap`, `tsum_congr`

The proof also uses 305 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
