---
note: "Gronwall-Bounded-Backward"
lean_digest: "sha256:58739a7007ee7d4caf211b7a5b4606ebbfc9951841405a2da399571ecea1257a"
---

<!-- generated:start -->
# Proof of Backward Gronwall inequality for bounded integrable functions

The record of the Lean proof of [[Gronwall-Bounded-Backward]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.TimeSpaces.gronwall_bounded_backward`, in `AnalysisBase.TimeSpaces.BoundedGronwall`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gronwall-Bounded-Forward]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `sub_self`, `sub_sub_cancel`, `sub_zero`
- Mathlib.Analysis (1): `enorm_ne_top`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `IntervalIntegrable.comp_sub_left`, `IntervalIntegrable.symm`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_comp_sub_left`, `intervalIntegral.integral_of_le`
- Mathlib.Order (2): `LE.le.trans`, `le_of_not_gt`

The proof also uses 107 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
