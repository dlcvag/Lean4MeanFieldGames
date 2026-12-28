---
note: "Signed-Riesz-Markov-Kakutani"
lean_digest: "sha256:0cbea042aa9eb9e6709906487b618af77da57ed582b5558d8290c60655dfa547"
---

<!-- generated:start -->
# Proof of The signed Riesz–Markov–Kakutani theorem

The record of the Lean proof of [[Signed-Riesz-Markov-Kakutani]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.signed_riesz_markov_kakutani`, in `AnalysisBase.FunctionalAnalysis.SignedRieszMarkovKakutani`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Signed-Riesz-Markov-Kakutani-Norm]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Real.ringHom_apply`, `abs_le`, `abs_of_nonneg`, `abs_of_pos`, `add_add_add_comm`, `add_le_add`, `add_neg_cancel`, `add_nonneg`, `add_tsub_cancel_of_le`, `add_zero`, `eq_neg_of_add_eq_zero_right`, `le_abs_self`, `map_add`, `map_neg`, `map_sub`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_max_of_nonneg`, `mul_one`, `neg_nonpos`, `smul_add`, `smul_zero`, `sub_eq_zero`, `sub_self`, `sub_zero`, `tsub_pos_of_lt`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (6): `ContinuousLinearMap.le_opNorm`, `Real.norm_eq_abs`, `exists_extension_of_le_sublinear`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Basic (4): `ENNReal.add_halves`, `ENNReal.add_lt_add`, `ENNReal.add_lt_add_left`, `ENNReal.half_pos`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.subset_union_left`, `Set.subset_union_right`, `Set.union_subset`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (20): `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasurableSet.exists_isClosed_sdiff_lt`, `MeasureTheory.Measure.InnerRegularWRT.mono`, `MeasureTheory.Measure.InnerRegularWRT.weaklyRegular_of_finite`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.le_iff'`, `MeasureTheory.Measure.measure_univ_eq_zero`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.variation_eq_zero`, `MeasureTheory.VectorMeasure.variation_sub_le`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.measureReal_eq_zero_iff`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_union_le`, `RealRMK.integral_rieszMeasure`
- Mathlib.Order (14): `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_irrefl`, `max_eq_right`, `max_le`, `sdiff_le_sdiff`
- Mathlib.Topology (8): `ContinuousLinearMap.ext_ring`, `ContinuousMap.apply_le_norm`, `ContinuousMap.continuous`, `ContinuousMap.ext`, `ContinuousMap.norm_le`, `HasCompactSupport.of_compactSpace`, `IsClosed.isCompact`, `IsClosed.union`

The proof also uses 323 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
