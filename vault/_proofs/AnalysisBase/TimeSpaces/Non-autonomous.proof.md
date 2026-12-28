---
note: "Non-autonomous"
lean_digest: "sha256:d2c3796b96f59fe80953dabcb4578a479986305dc48a3ba3c23c09c316bda379"
---

<!-- generated:start -->
# Proof of Non-autonomous linear and sublinear differential Grönwall inequalities

The record of the Lean proof of [[Non-autonomous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_mul_add`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`
- `AnalysisBase.TimeSpaces.le_of_hasDerivWithinAt_rpow_le_of_le_one`, in `AnalysisBase.TimeSpaces.DifferentialInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_nonneg`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_add_cancel`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_nonpos`, `neg_zero`, `one_mul`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (18): `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.exp`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mul`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.sub`, `Real.exp_add`, `Real.exp_le_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.rpow_le_one`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_one`, `Real.rpow_zero`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `convex_Icc`, `hasDerivWithinAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin`, `intervalIntegral.integral_const`, `intervalIntegral.integral_hasDerivWithinAt_right`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_same`, `measurableSet_Icc`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `Set.uIcc_subset_Icc`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (3): `ContinuousOn.mono`, `continuousOn_const`, `interior_subset`

The proof also uses 200 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
