---
note: "Truncation-Gradient-Norm"
lean_digest: "sha256:4d5b0c4b23e35697e13d7ab70ed8a3f5da2ef9b1bae52941354e6011a020cd80"
---

<!-- generated:start -->
# Proof of The gradient of a truncation has no larger norm

The record of the Lean proof of [[Truncation-Gradient-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.norm_gradient_posPartAbove_le_ae`, in `AnalysisBase.Sobolev.PosPartGradient`
- `AnalysisBase.Sobolev.norm_gradient_posPartAbove_le`, in `AnalysisBase.Sobolev.PosPartGradient`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[W1p-Truncation-Above]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Set.indicator_apply`
- Mathlib.Analysis (2): `norm_nonneg`, `norm_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.Lp.norm_le_norm_of_ae_le`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`
- TauCeti.Analysis (1): `TauCeti.W1p.gradient_posPartAbove_ae`

The proof also uses 78 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
