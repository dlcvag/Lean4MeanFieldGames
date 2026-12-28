---
note: "Gronwall-Integral-Form"
lean_digest: "sha256:f70587ca489975e333eb32905ecdfbd250befb8a74ac70731916e46df8eeef49"
---

<!-- generated:start -->
# Proof of Integral form of Grönwall's inequality

The record of the Lean proof of [[Gronwall-Integral-Form]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.gronwall_integral_le`, in `AnalysisBase.TimeSpaces.CauchyLipschitz`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_zero`, `div_one`, `mul_le_mul_of_nonneg_left`, `mul_one`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (7): `HasDerivWithinAt.continuousOn`, `HasDerivWithinAt.liminf_right_slope_le`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `Real.exp_zero`, `gronwallBound_of_K_ne_0`, `le_gronwallBound_of_liminf_deriv_right_le`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter_nhdsWithin`, `intervalIntegral.integral_hasDerivWithinAt_right`, `intervalIntegral.integral_same`, `measurableSet_Icc`
- Mathlib.Order (10): `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ici_inter_Iio`, `Set.Ico_subset_Icc_self`, `Set.uIcc_subset_Icc`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (3): `ContinuousOn.mono`, `Iio_mem_nhds`, `inter_mem_nhdsWithin`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
