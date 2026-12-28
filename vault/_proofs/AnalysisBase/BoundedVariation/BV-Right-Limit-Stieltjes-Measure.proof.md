---
note: "BV-Right-Limit-Stieltjes-Measure"
lean_digest: "sha256:be39a4e3e725c24e220ae35119d0048c2f957b9713ec80ffaba9b5ce737767f9"
---

<!-- generated:start -->
# Proof of Right limits preserve the Stieltjes measure

The record of the Lean proof of [[BV-Right-Limit-Stieltjes-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_rightLim_vectorMeasure`, in `AnalysisBase.BoundedVariation.Sectional`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (2): `BoundedVariationOn.vectorMeasure_Icc`, `MeasureTheory.VectorMeasure.ext_of_Icc`
- Mathlib.Topology (5): `BoundedVariationOn.rightLim`, `BoundedVariationOn.tendsto_leftLim`, `BoundedVariationOn.tendsto_rightLim`, `leftLim_rightLim`, `rightLim_rightLim`

The proof also uses 49 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
