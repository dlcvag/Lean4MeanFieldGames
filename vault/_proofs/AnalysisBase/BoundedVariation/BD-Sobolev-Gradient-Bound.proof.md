---
note: "BD-Sobolev-Gradient-Bound"
lean_digest: "sha256:a32f9703e1b350ffd6c4523abacb45b5904c8729807dac599ef0e303122fa206"
---

<!-- generated:start -->
# Proof of Total deformation of a Sobolev field is bounded by its gradient

The record of the Lean proof of [[BD-Sobolev-Gradient-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.deformationVariation_le_lintegral_grad`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BD-Derivative]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[BD-Sobolev-Symmetric-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_le_sum`, `sq_nonneg`
- Mathlib.Analysis (1): `Real.sqrt_le_sqrt`
- Mathlib.Basic (1): `ENNReal.ofReal_le_ofReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.lintegral_mono`
- Mathlib.Order (2): `LE.le.trans`, `le_of_not_gt`

The proof also uses 205 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
