---
note: "Zmatrix-Invertible-Inverse-Nonneg"
lean_digest: "sha256:8b3b08168f73b8e6af24da98fcd3453a469255616735e9ad65d7748dc123bf79"
---

<!-- generated:start -->
# Proof of Invertibility and positivity of the inverse of a monotone matrix

The record of the Lean proof of [[Zmatrix-Invertible-Inverse-Nonneg]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.zMatrix_mulVec_bijective`, in `NumericsBase.Schemes.MonotoneMatrix`
- `NumericsBase.Schemes.zMatrix_isUnit_and_inv_nonneg`, in `NumericsBase.Schemes.MonotoneMatrix`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `neg_eq_zero`, `one_smul`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos`, `sub_self`
- Mathlib.Data (7): `Finite.exists_max`, `Matrix.mulVec_mulVec`, `Matrix.mulVec_single`, `Matrix.mulVec_sub`, `Matrix.mulVec_zero`, `Matrix.one_mulVec`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (4): `Matrix.isUnit_iff_isUnit_det`, `Matrix.mulVec_injective_iff_isUnit`, `Matrix.mulVec_surjective_iff_isUnit`, `Matrix.mul_nonsing_inv`
- Mathlib.Order (7): `Eq.ge`, `Eq.le`, `LT.lt.le`, `le_antisymm`, `le_of_not_gt`, `lt_of_lt_of_le`, `not_le`

The proof also uses 182 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
