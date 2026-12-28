---
note: "Norm-Inner-LpPairing-Le"
lean_digest: "sha256:d54ef324afbf7afa04a2d9a3c095dfaca9295dc33d746c3c0ca2a7e4e916b874"
---

<!-- generated:start -->
# Proof of Norm bound for the vector-valued Lp pairing

The record of the Lean proof of [[Norm-Inner-LpPairing-Le]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.norm_inner_lpPairing_le`, in `AnalysisBase.Lp.VectorPairing`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `mul_le_mul_of_nonneg_right`, `one_mul`
- Mathlib.Analysis (3): `ContinuousLinearMap.opNorm_le_bound`, `norm_innerSL_le`, `norm_nonneg`
- Mathlib.MeasureTheory (3): `ContinuousLinearMap.norm_holder_apply_apply_le`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`

The proof also uses 92 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
