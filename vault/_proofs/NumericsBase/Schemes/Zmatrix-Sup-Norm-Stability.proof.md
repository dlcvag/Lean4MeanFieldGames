---
note: "Zmatrix-Sup-Norm-Stability"
lean_digest: "sha256:9e7384f92732647cdd21f2f95c4467ab7d592ca6528e6b690aa3836612411182"
---

<!-- generated:start -->
# Proof of Supremum-norm stability of a monotone matrix

The record of the Lean proof of [[Zmatrix-Sup-Norm-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.zMatrix_norm_le_inv_mul_norm_mulVec`, in `NumericsBase.Schemes.MonotoneMatrix`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `abs_le`, `div_one`, `inv_pos_of_pos`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `neg_eq_zero`, `neg_le_neg_iff`, `neg_neg`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos`, `sub_self`
- Mathlib.Analysis (4): `Real.norm_eq_abs`, `norm_le_pi_norm`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Data (5): `Finite.exists_max`, `Matrix.mulVec_neg`, `Matrix.mulVec_sub`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
