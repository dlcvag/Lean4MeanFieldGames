---
note: "Extended-Inverse-Properties"
lean_digest: "sha256:c562d95d6029a825aaa3d863cfcf581a198fdd61870957b2c2107413bc68ad62"
---

<!-- generated:start -->
# Proof of Properties of the extended inverse

The record of the Lean proof of [[Extended-Inverse-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Systems.existsUnique_isExtendedInverse`, in `MFG.Systems.ExtendedInverse`
- `MFG.Systems.g_extendedInverse`, in `MFG.Systems.ExtendedInverse`
- `MFG.Systems.monotone_extendedInverse`, in `MFG.Systems.ExtendedInverse`
- `MFG.Systems.continuous_extendedInverse`, in `MFG.Systems.ExtendedInverse`
- `MFG.Systems.complementarity_iff_eq_extendedInverse`, in `MFG.Systems.ExtendedInverse`

## Prerequisites

### Used in the statement

- [[Extended-Inverse]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `abs_lt`, `abs_of_nonneg`, `abs_zero`, `mul_eq_zero`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (20): `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Ici_self`, `Set.mem_Ici`, `StrictMonoOn.injOn`, `StrictMonoOn.le_iff_le`, `StrictMonoOn.lt_iff_lt`, `eq_or_lt_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `lt_or_ge`, `lt_trichotomy`, `max_lt`, `min_le_left`, `min_le_right`, `not_bddAbove_iff`
- Mathlib.Topology (5): `ContinuousOn.mono`, `Metric.continuousAt_iff`, `Real.dist_eq`, `continuous_iff_continuousAt`, `intermediate_value_Icc`

The proof also uses 197 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
