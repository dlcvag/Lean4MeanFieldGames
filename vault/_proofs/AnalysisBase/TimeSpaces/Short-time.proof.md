---
note: "Short-time"
lean_digest: "sha256:4a84d0e73554d0d7e66fec9e71cf1eeeecee543ebdbe461cab4e63b6ab47f550"
---

<!-- generated:start -->
# Proof of Short-time superlinear Bernoulli and Bihari inequalities

The record of the Lean proof of [[Short-time]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_one_add_rpow_short_time`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`
- `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_short_time`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`
- `AnalysisBase.TimeSpaces.le_of_integral_rpow_le_short_time`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `add_zero`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_left`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_add_cancel`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_div_pos`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (22): `ContinuousOn.rpow_const`, `HasDerivWithinAt.add`, `HasDerivWithinAt.const_add`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.rpow_const`, `Real.add_rpow_le_rpow_add`, `Real.inv_rpow`, `Real.mul_rpow`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_neg`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `convex_Icc`, `hasDerivWithinAt_id`, `monotoneOn_of_hasDerivWithinAt_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (6): `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin`, `intervalIntegral.integral_hasDerivWithinAt_right`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_same`, `measurableSet_Icc`
- Mathlib.Order (10): `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.uIcc_subset_Icc`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (2): `ContinuousOn.mono`, `interior_subset`

The proof also uses 279 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
