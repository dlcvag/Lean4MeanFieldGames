---
note: "Rectangle-Eq-Zero-Of-Integral-Zero"
lean_digest: "sha256:ca702962333f05a4437670db49738e8417ebccaaa03941b78da3440a7fc0a27a"
---

<!-- generated:start -->
# Proof of A nonnegative continuous function with zero integral on a rectangle vanishes

The record of the Lean proof of [[Rectangle-Eq-Zero-Of-Integral-Zero]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_eq_zero_of_integral_eq_zero`, in `AnalysisBase.Domains.RectangleParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Set.prod_mono`
- Mathlib.MeasureTheory (6): `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`
- Mathlib.Order (3): `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `le_refl`
- Mathlib.Topology (8): `ContinuousOn.mono`, `IsCompact.prod`, `IsOpen.prod`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_prod_eq`, `continuousOn_const`, `isOpen_Ioo`

The proof also uses 82 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
