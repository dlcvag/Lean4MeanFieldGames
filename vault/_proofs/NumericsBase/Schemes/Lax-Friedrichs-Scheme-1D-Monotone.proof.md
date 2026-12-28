---
note: "Lax-Friedrichs-Scheme-1D-Monotone"
lean_digest: "sha256:a651bb730307c441e5183686c70ec66323721c07c1e6cb0884e7425c962c148d"
---

<!-- generated:start -->
# Proof of The one-dimensional Lax–Friedrichs type scheme is monotone (monotonicity only)

The record of the Lean proof of [[Lax-Friedrichs-Scheme-1D-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.laxFriedrichs1D_eq_zero_iff`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.laxFriedrichs1DUpdate_mono`, in `NumericsBase.Schemes.SchemeExamples`
- `NumericsBase.Schemes.laxFriedrichs1DOperator_isMonotoneScheme`, in `NumericsBase.Schemes.SchemeExamples`

## Prerequisites

### Used in the statement

- [[Approximation-Scheme-Conditions]]
- [[Lax-Friedrichs-Scheme-1D]]
- [[Upwind-Scheme]]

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

The proof also uses 280 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
