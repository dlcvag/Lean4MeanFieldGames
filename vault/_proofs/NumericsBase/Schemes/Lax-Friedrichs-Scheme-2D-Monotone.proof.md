---
note: "Lax-Friedrichs-Scheme-2D-Monotone"
lean_digest: "sha256:e31a3670c6b9ac74aeb76f5aba5c24147c5a0b21ebbd4e8b012f359a796578d2"
---

<!-- generated:start -->
# Proof of The two-dimensional Lax–Friedrichs type scheme is monotone (monotonicity only)

The record of the Lean proof of [[Lax-Friedrichs-Scheme-2D-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.laxFriedrichs2D_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.laxFriedrichs2DUpdate_mono`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.laxFriedrichs2DOperator_isMonotoneScheme`, in `NumericsBase.Schemes.SchemeExamples`

## Prerequisites

### Used in the statement

- [[Approximation-Scheme-Conditions]]
- [[Lax-Friedrichs-Scheme-2D]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `abs_le`, `abs_neg`, `abs_of_nonneg`, `add_zero`, `div_div_eq_mul_div`, `div_le_div_of_nonneg_right`, `div_nonneg`, `div_one`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_le_sub_left`, `sub_nonneg`, `sub_zero`
- Mathlib.Analysis (2): `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`
- Mathlib.Data (4): `Int.cast_add`, `Nat.cast_one`, `Nat.cast_sub`, `Nat.cast_zero`
- Mathlib.Order (4): `LE.le.trans`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Topology (2): `Real.dist_eq`, `lipschitzWith_iff_dist_le_mul`

The proof also uses 283 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
