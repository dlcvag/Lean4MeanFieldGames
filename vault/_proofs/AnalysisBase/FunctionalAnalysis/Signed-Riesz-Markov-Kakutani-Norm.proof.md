---
note: "Signed-Riesz-Markov-Kakutani-Norm"
lean_digest: "sha256:4b8ed241f3d8333baed3f8f7b222c57e6ccf2825cf535d96d0fb0da297699c05"
---

<!-- generated:start -->
# Proof of Norm in the signed Riesz–Markov–Kakutani theorem

The record of the Lean proof of [[Signed-Riesz-Markov-Kakutani-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani_norm`, in `AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_zero`, `le_abs_self`, `le_of_forall_pos_le_add`, `mul_comm`, `mul_le_of_le_one_right`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_smul`, `sub_eq_add_neg`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_sub`
- Mathlib.Analysis (5): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_lsmul`, `Real.norm_eq_abs`, `norm_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_univ`
- Mathlib.MeasureTheory (22): `Continuous.integrable_of_hasCompactSupport`, `MeasurableSet.compl`, `MeasurableSet.univ`, `MeasureTheory.Integrable.exists_boundedContinuous_integral_sub_le`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.SignedMeasure.toJordanDecomposition_spec`, `MeasureTheory.SignedMeasure.toMeasureOfLEZero_real_apply`, `MeasureTheory.SignedMeasure.toMeasureOfZeroLE_real_apply`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.Integrable.sub`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_sub`, `MeasureTheory.VectorMeasure.norm_integral_le_integral_norm`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_mono`, `MeasureTheory.measureReal_add_apply`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_ne_top`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `LE.le.trans`, `le_antisymm`, `le_max_left`, `le_of_not_ge`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `min_eq_left`, `min_eq_right`, `min_le_left`, `sup_of_le_right`
- Mathlib.Topology (7): `Continuous.inf`, `Continuous.sup`, `ContinuousMap.continuous`, `ContinuousMap.norm_coe_le_norm`, `ContinuousMap.norm_le`, `HasCompactSupport.of_compactSpace`, `continuous_const`

The proof also uses 270 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
