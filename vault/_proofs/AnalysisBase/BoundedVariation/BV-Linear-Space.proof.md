---
note: "BV-Linear-Space"
lean_digest: "sha256:4194448f0f75c56bfac50663c93a449ae5c8bf4b2cbc2559159a79f7cdbd1880"
---

<!-- generated:start -->
# Proof of Linearity of the BV class

The record of the Lean proof of [[BV-Linear-Space]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_linear_space`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Variation-Seminorm]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Basic (3): `ENNReal.add_lt_top`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_lt_top`
- Mathlib.MeasureTheory (3): `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.smul`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`
- Mathlib.Order (1): `LE.le.trans_lt`

The proof also uses 70 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
