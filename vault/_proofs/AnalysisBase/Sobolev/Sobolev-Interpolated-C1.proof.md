---
note: "Sobolev-Interpolated-C1"
lean_digest: "sha256:d39ee438c860946c6af1b448cb6d4c4aefce4d7d365df9d96eaafc4e5c6c900a"
---

<!-- generated:start -->
# Proof of Interpolated Sobolev inequality for compactly supported $C^1$ functions

The record of the Lean proof of [[Sobolev-Interpolated-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.sobolev_interpolated_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gagliardo-Nirenberg-Sobolev-C1]]
- [[Lyapunov-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `add_le_add`, `add_pos'`, `div_le_one`, `div_ne_zero`, `div_nonneg`, `div_one`, `inv_anti₀`, `inv_lt_inv₀`, `inv_pos`, `inv_pos_of_pos`, `le_add_self`, `le_self_add`, `mul_add`, `mul_le_mul'`, `mul_ne_zero`, `mul_nonneg`, `mul_one`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `tsub_pos_of_lt`, `zero_lt_one`
- Mathlib.Analysis (4): `ContDiff.continuous`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_one`
- Mathlib.Basic (22): `ENNReal.coe_div`, `ENNReal.coe_lt_coe`, `ENNReal.coe_mul`, `ENNReal.coe_natCast`, `ENNReal.coe_ne_top`, `ENNReal.coe_ne_zero`, `ENNReal.coe_sub`, `ENNReal.coe_toNNReal`, `ENNReal.coe_toReal`, `ENNReal.ofReal_add`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_pos`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_div`, `NNReal.coe_mul`, `NNReal.coe_natCast`, `NNReal.coe_sub`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `Continuous.aestronglyMeasurable`
- Mathlib.Order (15): `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.ne_top`, `LT.lt.trans`, `LT.lt.trans_le`, `Ne.lt_top`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`

The proof also uses 311 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
