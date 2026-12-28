---
note: "Periodic-Integral-Mean-Bound"
lean_digest: "sha256:62f639ed39db2f256d1eb8956e0395a39b9f35e74d463d9c9eb2abf40edb1413"
---

<!-- generated:start -->
# Proof of Integral of a nonnegative periodic function over a long interval

The record of the Lean proof of [[Periodic-Integral-Mean-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.periodic_one_intervalIntegral_sub_mean_abs_le`, in `AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`
- `AnalysisBase.FunctionalAnalysis.periodic_intervalIntegral_sub_mean_abs_le`, in `AnalysisBase.FunctionalAnalysis.PeriodicIntegralBound`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `Int.floor_le`, `Int.lt_floor_add_one`, `abs_le`, `div_lt_iff₀`, `div_one`, `le_div_iff₀`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `one_mul`, `sub_eq_zero_of_eq`, `sub_nonneg`, `zero_add`, `zero_lt_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.MeasureTheory (5): `Continuous.intervalIntegrable`, `Function.Periodic.intervalIntegral_add_eq`, `Function.Periodic.intervalIntegral_add_zsmul_eq`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_nonneg`
- Mathlib.Order (6): `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_trans`, `max_le`

The proof also uses 176 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
