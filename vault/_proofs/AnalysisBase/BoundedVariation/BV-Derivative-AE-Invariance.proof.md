---
note: "BV-Derivative-AE-Invariance"
lean_digest: "sha256:92798707e531301fb5e3fd26561c56367ba964bfaf9815f0ced0df50c9aa0303"
---

<!-- generated:start -->
# Proof of The BV derivative depends only on the a.e. class

The record of the Lean proof of [[BV-Derivative-AE-Invariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.hasBVGradient_congr_ae`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (2): `MeasureTheory.Integrable.congr`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (2): `Filter.Eventually.mono`, `Filter.EventuallyEq.symm`

The proof also uses 82 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
