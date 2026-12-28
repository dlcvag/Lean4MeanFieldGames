---
note: "Coercive-Of-Rpow-Lower-Bound-At-Point"
lean_digest: "sha256:20191e15e5ea24849880cbe696c1994a04e132719105bfcae5dd0c56766b9bba"
---

<!-- generated:start -->
# Proof of Coercivity from a power lower bound at any base point

The record of the Lean proof of [[Coercive-Of-Rpow-Lower-Bound-At-Point]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound_at`, in `AnalysisBase.Monotone.StrictUniqueness`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `div_le_iff₀'`, `div_pos`, `le_div_iff₀`, `le_mul_of_one_le_right`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_pos`, `sub_pos`, `zero_lt_one`
- Mathlib.Analysis (8): `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `norm_nonneg`, `norm_sub_norm_le`, `tendsto_norm_cobounded_atTop`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (19): `Filter.Eventually.filter_mono`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.mem_inf_of_right`, `Filter.mem_principal_self`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `inf_le_left`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`

The proof also uses 198 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
