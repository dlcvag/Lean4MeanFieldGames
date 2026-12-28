---
note: "Periodic-Grid-Spectral-Gap"
lean_digest: "sha256:8d689d875a71b7086c720fc4c0aa759c846b7109c8d29674b774a5c4829513f7"
---

<!-- generated:start -->
# Proof of Bounds and limit of the discrete spectral gap on the periodic grid

The record of the Lean proof of [[Periodic-Grid-Spectral-Gap]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.periodicGridGap_bounds`, in `NumericsBase.Schemes.PeriodicGridPoincare`
- `NumericsBase.Schemes.tendsto_periodicGridGap`, in `NumericsBase.Schemes.PeriodicGridPoincare`

## Prerequisites

### Used in the statement

- [[Periodic-Grid-Difference-Operators]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `div_eq_inv_mul`, `div_le_div_of_nonneg_left`, `div_nonneg`, `div_one`, `div_pos`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_le_pow_left₀`, `pow_lt_pow_left₀`, `pow_pos`, `sub_zero`, `two_ne_zero`, `zero_add`
- Mathlib.Analysis (8): `HasDerivAt.tendsto_slope_zero`, `Real.cos_zero`, `Real.hasDerivAt_sin`, `Real.mul_le_sin`, `Real.pi_pos`, `Real.sin_lt`, `Real.sin_pos_of_pos_of_lt_pi`, `Real.sin_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.Order (13): `Filter.Eventually.mono`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (5): `Filter.Tendsto.div_atTop`, `Filter.Tendsto.mul`, `Filter.Tendsto.pow`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`

The proof also uses 240 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
