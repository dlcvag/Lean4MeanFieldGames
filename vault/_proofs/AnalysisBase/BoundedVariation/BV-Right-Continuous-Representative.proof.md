---
note: "BV-Right-Continuous-Representative"
lean_digest: "sha256:26c412bdb086e03155de5dfd2ea5f73dee69f8bfb199ef3c04fde5bba7c6bfad"
---

<!-- generated:start -->
# Proof of Right-continuous representatives of BV functions

The record of the Lean proof of [[BV-Right-Continuous-Representative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_exists_right_continuous_representative`, in `AnalysisBase.BoundedVariation.Sectional`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (2): `BoundedVariationOn.variation_vectorMeasure_Ioo_right`, `Set.Countable.ae_notMem`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (5): `BoundedVariationOn.continuousWithinAt_rightLim`, `BoundedVariationOn.countable_not_continuousAt`, `BoundedVariationOn.rightLim`, `ContinuousAt.continuousWithinAt`, `ContinuousWithinAt.rightLim_eq`

The proof also uses 49 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
