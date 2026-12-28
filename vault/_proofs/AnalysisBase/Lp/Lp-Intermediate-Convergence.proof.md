---
note: "Lp-Intermediate-Convergence"
lean_digest: "sha256:7e686d745cd5bf92940376944675755270168065eeba36daa1633e4e2f0b8585"
---

<!-- generated:start -->
# Proof of Intermediate $L^q$ convergence from $L^p$ convergence and uniform $L^r$ bounds

The record of the Lean proof of [[Lp-Intermediate-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_eLpNorm_of_tendsto_eLpNorm_of_le`, in `AnalysisBase.Lp.IntermediateConvergence`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lp-Intermediate-Convergence-Sub]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_le_add`
- Mathlib.Basic (1): `ENNReal.add_ne_top`
- Mathlib.MeasureTheory (1): `MeasureTheory.eLpNorm_sub_le`
- Mathlib.Order (2): `LE.le.trans`, `LT.lt.le`

The proof also uses 23 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
