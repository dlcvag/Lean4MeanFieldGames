---
note: "BV-Derivative-Uniqueness"
lean_digest: "sha256:4517f94ceab0e77f2caa5ff54d31baa6ee661dee5ff6396f9bbdbfa7428604d4"
---

<!-- generated:start -->
# Proof of Uniqueness of the BV derivative

The record of the Lean proof of [[BV-Derivative-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.gradient_unique`, in `AnalysisBase.BoundedVariation.DerivativeInterface`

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

- [[Vector-Measure-Fundamental-Lemma]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_zero`, `neg_injective`, `sub_eq_zero`, `zero_le`
- Mathlib.Analysis (2): `ContDiff.of_le`, `PiLp.ext`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.MeasureTheory (3): `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.variation_sub_le`, `MeasureTheory.isFiniteMeasure_of_le`
- Mathlib.Order (2): `le_antisymm`, `le_top`

The proof also uses 130 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
