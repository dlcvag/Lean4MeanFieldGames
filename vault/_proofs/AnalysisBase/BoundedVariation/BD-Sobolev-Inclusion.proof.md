---
note: "BD-Sobolev-Inclusion"
lean_digest: "sha256:f6296f5a35e91a8c67d58a8e66adcbc671b1a05352ce0f52cb12cd22ff05fbf4"
---

<!-- generated:start -->
# Proof of Sobolev fields have bounded deformation

The record of the Lean proof of [[BD-Sobolev-Inclusion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.memBD_of_weakGradient`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BD-Derivative]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[BD-Sobolev-Gradient-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Finset.sum_sq_le_sq_sum_of_nonneg`, `abs_nonneg`, `sq_abs`
- Mathlib.Analysis (1): `Real.sqrt_le_left`
- Mathlib.Basic (1): `ENNReal.ofReal_le_ofReal`
- Mathlib.MeasureTheory (4): `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.lintegral_lt_top`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.lintegral_mono`
- Mathlib.Order (2): `LE.le.trans_lt`, `lt_of_le_of_lt`

The proof also uses 85 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
