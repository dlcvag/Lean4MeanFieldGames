---
note: "Single-step"
lean_digest: "sha256:fb558fa14707ce7b46aa8c3fe97c9ceac0ae8d5525a845ceb7e3179b38229a27"
---

<!-- generated:start -->
# Proof of Single-step and iterated time-weighted differential inequalities

The record of the Lean proof of [[Single-step]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_mul_rpow`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`
- `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_one_add_mul_rpow`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`
- `AnalysisBase.TimeSpaces.iterated_le_of_hasDerivWithinAt_const_mul_rpow`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `add_comm`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `div_nonneg`, `div_one`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `one_le_pow₀`, `one_mul`, `one_ne_zero`, `pow_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_div`, `zero_le_two`, `zero_lt_one`
- Mathlib.Analysis (13): `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `Real.mul_rpow`, `Real.one_le_rpow`, `Real.rpow_add`, `Real.rpow_le_one`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `enorm_ne_top`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (16): `IntervalIntegrable.mul_const`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.intervalIntegrable`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.integrableOn_const`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mul_const`, `intervalIntegral.integral_nonneg`, `intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le`, `measure_Icc_lt_top`
- Mathlib.Order (14): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Icc_subset_Icc_left`, `Set.Icc_subset_Icc_right`, `Set.uIcc_of_le`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (3): `ContinuousOn.mono`, `Icc_mem_nhds`, `nhdsWithin_le_nhds`

The proof also uses 299 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
