---
note: "BV-Coordinate-Derivative-Lebesgue-Decomposition"
lean_digest: "sha256:5362e172689f6835eb1629b7fd79d3cbe1bbc460bf7c1f46cc292dd599b46cbe"
---

<!-- generated:start -->
# Proof of Lebesgue decomposition of a coordinate of a BV derivative

The record of the Lean proof of [[BV-Coordinate-Derivative-Lebesgue-Decomposition]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.HasBVGradient.coord_decomposition`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BV-Derivative]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Signed-Derivative-Decomposition-Null-Sets]]
- [[Signed-Derivative-Lebesgue-Decomposition]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `PiLp.enorm_apply_le`
- Mathlib.MeasureTheory (2): `MeasureTheory.VectorMeasure.enorm_measure_le_variation`, `MeasureTheory.VectorMeasure.variation_le_of_forall_enorm_le`
- Mathlib.Order (4): `LE.le.trans`, `LE.le.trans_eq`, `bot_le`, `le_antisymm`

The proof also uses 114 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
