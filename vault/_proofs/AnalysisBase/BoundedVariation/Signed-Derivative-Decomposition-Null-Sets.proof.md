---
note: "Signed-Derivative-Decomposition-Null-Sets"
lean_digest: "sha256:cd59c7c2681bf8d0d4484f3fb9246e94a1174aa8a24cc8a7b221712c5021a5bd"
---

<!-- generated:start -->
# Proof of Null sets of the parts of a signed Lebesgue decomposition

The record of the Lean proof of [[Signed-Derivative-Decomposition-Null-Sets]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.signedMeasure_decomposition_null`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_comm`, `add_le_add`, `add_zero`, `eq_sub_iff_add_eq`
- Mathlib.MeasureTheory (7): `MeasureTheory.Measure.le_iff'`, `MeasureTheory.Measure.singularPart_le`, `MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq`, `MeasureTheory.SignedMeasure.singularPart_totalVariation`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.variation_sub_le`
- Mathlib.Order (3): `LE.le.trans_eq`, `bot_le`, `le_antisymm`

The proof also uses 67 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
