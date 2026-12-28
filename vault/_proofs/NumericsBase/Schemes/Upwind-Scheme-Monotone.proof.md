---
note: "Upwind-Scheme-Monotone"
lean_digest: "sha256:6d7e71176b05c9e50fcbaa66ab347be3db323f5d8bc2849ca855f8adc99080c2"
---

<!-- generated:start -->
# Proof of The upwind scheme is monotone under the CFL condition (monotonicity only)

The record of the Lean proof of [[Upwind-Scheme-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.upwind_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.upwindUpdate_convex_weights`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.upwindUpdate_mono`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.upwind_eq_centered_sub_viscosity`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.upwindOperator_isMonotoneScheme`, in `NumericsBase.Schemes.SchemeExamples`

## Prerequisites

### Used in the statement

- [[Approximation-Scheme-Conditions]]
- [[Upwind-Scheme]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_le_add`, `add_zero`, `div_le_div_of_nonneg_right`, `div_nonneg`, `div_one`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_le_sub_left`, `sub_nonneg`, `sub_zero`
- Mathlib.Analysis (2): `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`
- Mathlib.Data (4): `Int.cast_add`, `Nat.cast_one`, `Nat.cast_sub`, `Nat.cast_zero`
- Mathlib.Order (1): `LT.lt.le`

The proof also uses 246 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
