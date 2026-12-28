---
note: "Rectangle-BV-Pairing-Limit"
lean_digest: "sha256:b9e2e28717de92aef13b1ff3f20e9f9a6960af9cf75652c668ee5c29c8a4f293"
---

<!-- generated:start -->
# Proof of Lemma 3.8: limits of pairings with derivatives of zero-trace approximations of a BV function on a rectangle

The record of the Lean proof of [[Rectangle-BV-Pairing-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.exists_traces_and_tendsto_integral_mul_deriv_of_memBV`, in `AnalysisBase.BoundedVariation.RectangleLimit`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[BV-Rectangle-Traces-Gauss-Green]]
- [[Rectangle-BV-Pairing-Limit-Given-Traces]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `mul_one`
- Mathlib.Analysis (2): `contDiff_fst`, `fderiv_fst`
- Mathlib.MeasureTheory (2): `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.congr_fun`
- Mathlib.Topology (2): `IsOpen.prod`, `isOpen_Ioo`

The proof also uses 97 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
