---
note: "Arrow-Hurwicz-Contraction-Step"
lean_digest: "sha256:8b231b159b6e3126652a327837e4d56f98da631bb589693cf710f2d76999ad2e"
---

<!-- generated:start -->
# Proof of Contraction Bound for Symmetric Coercive Operators

The record of the Lean proof of [[Arrow-Hurwicz-Contraction-Step]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.norm_id_sub_smul_lt_one_of_symmetric_coercive`, in `AnalysisBase.Convex.Uzawa`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `abs_le`, `abs_lt`, `abs_nonneg`, `abs_of_pos`, `div_mul_cancel₀`, `div_one`, `div_pos`, `le_abs_self`, `le_of_mul_le_mul_left`, `le_of_mul_le_mul_right`, `map_add`, `map_sub`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_abs_le`, `neg_eq_zero`, `neg_le_abs`, `one_mul`, `one_ne_zero`, `smul_apply`, `sq_nonneg`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `zero_apply`, `zero_lt_one`
- Mathlib.Analysis (19): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `RCLike.conj_to_real`, `Real.norm_eq_abs`, `inner_add_left`, `inner_add_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_add_sq_real`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_sq_real`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (13): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt`, `ne_of_gt`
- Mathlib.Topology (2): `ContinuousLinearMap.ext`, `ContinuousLinearMap.id_apply`

The proof also uses 253 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
