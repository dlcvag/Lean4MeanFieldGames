---
note: "Signed-Derivative-Lebesgue-Decomposition"
lean_digest: "sha256:7d6741e9a89acb831a49d9194881c359684947f6074dce711db1c0b915d6f13c"
---

<!-- generated:start -->
# Proof of Lebesgue decomposition of a signed measure

The record of the Lean proof of [[Signed-Derivative-Lebesgue-Decomposition]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.signedMeasure_decomposition`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_comm`
- Mathlib.MeasureTheory (7): `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SignedMeasure.integrable_rnDeriv`, `MeasureTheory.SignedMeasure.mutuallySingular_ennreal_iff`, `MeasureTheory.SignedMeasure.mutuallySingular_singularPart`, `MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure`

The proof also uses 52 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
