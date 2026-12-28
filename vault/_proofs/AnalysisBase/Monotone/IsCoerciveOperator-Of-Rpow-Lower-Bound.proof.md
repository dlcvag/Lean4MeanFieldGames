---
note: "IsCoerciveOperator-Of-Rpow-Lower-Bound"
lean_digest: "sha256:38e74e84aa1dc109bded5ac327ce6d67bd8c4f7b4a8df5b92e9bef31e46f4cae"
---

<!-- generated:start -->
# Proof of Coercivity from an eventual superlinear lower bound

The record of the Lean proof of [[IsCoerciveOperator-Of-Rpow-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.isCoerciveOperator_of_rpow_lower_bound`, in `AnalysisBase.Monotone.AffineVariationalInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Coercive-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_nonneg`, `div_le_iff₀`, `le_abs_self`, `le_div_iff₀`, `le_mul_of_one_le_right`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `neg_neg_of_pos`, `sub_zero`
- Mathlib.Analysis (4): `Real.rpow_add`, `Real.rpow_one`, `tendsto_norm_cobounded_atTop`, `tendsto_rpow_atTop`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (9): `Filter.Tendsto.comp`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.eventually_inf_principal`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LT.lt.le`, `le_of_not_gt`, `lt_of_not_ge`

The proof also uses 133 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
