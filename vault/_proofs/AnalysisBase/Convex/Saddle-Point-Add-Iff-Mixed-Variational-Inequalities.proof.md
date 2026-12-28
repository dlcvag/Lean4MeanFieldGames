---
note: "Saddle-Point-Add-Iff-Mixed-Variational-Inequalities"
lean_digest: "sha256:681d641285cf17c958b08a2bd1dc510ba83603b9103abcefeef41f1d9843ba9b"
---

<!-- generated:start -->
# Proof of Mixed Variational Inequality Characterization of Saddle Points for L = M + N

The record of the Lean proof of [[Saddle-Point-Add-Iff-Mixed-Variational-Inequalities]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.isSaddlePointOn_add_iff_mixed_variational_inequalities`, in `AnalysisBase.Convex.SaddlePoints`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `add_zero`, `inv_mul_le_iff₀`, `le_inv_mul_iff₀`, `mul_one`, `neg_apply`, `one_pos`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (3): `ConcaveOn.neg`, `HasDerivAt.neg`, `HasDerivAt.tendsto_slope_zero_right`
- Mathlib.Data (16): `EReal.add_ne_top`, `EReal.coe_add`, `EReal.coe_add_top`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.top_add_of_ne_bot`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (10): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `le_of_not_gt`, `le_top`, `lt_top_iff_ne_top`, `not_lt_top_iff`, `top_le_iff`
- Mathlib.Topology (3): `Ioo_mem_nhdsGT`, `ge_of_tendsto`, `le_of_tendsto`

The proof also uses 251 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
