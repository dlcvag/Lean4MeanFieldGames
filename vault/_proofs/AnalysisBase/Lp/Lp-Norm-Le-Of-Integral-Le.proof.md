---
note: "Lp-Norm-Le-Of-Integral-Le"
lean_digest: "sha256:42bd4065ed0434f2fe03994aadec6bd80b7e7606ba85fe3cd457e066091f8d0e"
---

<!-- generated:start -->
# Proof of Lr norm bounded by the integral of the r-th power

The record of the Lean proof of [[Lp-Norm-Le-Of-Integral-Le]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.norm_le_of_integral_le`, in `AnalysisBase.Lp.WeakLimitPairings`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Lp-Norm-Rpow-Integral]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `div_pos`
- Mathlib.Analysis (3): `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `norm_nonneg`
- Mathlib.Data (1): `Nat.cast_one`
- Mathlib.MeasureTheory (3): `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.integral_nonneg`
- Mathlib.Order (1): `le_of_lt`

The proof also uses 64 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
