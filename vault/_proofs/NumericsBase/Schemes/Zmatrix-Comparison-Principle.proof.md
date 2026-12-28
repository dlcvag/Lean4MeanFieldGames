---
note: "Zmatrix-Comparison-Principle"
lean_digest: "sha256:9ffa6c4e694d11ca0e2bd9f46e3c20ebcc27d5143784e46d3e1204f42d1cd30e"
---

<!-- generated:start -->
# Proof of Comparison principle for a monotone matrix with a row-sum margin

The record of the Lean proof of [[Zmatrix-Comparison-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.zMatrix_le_of_mulVec_le`, in `NumericsBase.Schemes.MonotoneMatrix`
- `NumericsBase.Schemes.zMatrix_add_diagonal_le_of_mulVec_le`, in `NumericsBase.Schemes.MonotoneMatrix`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `add_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos`, `sub_self`
- Mathlib.Data (4): `Finite.exists_max`, `Matrix.diagonal_apply_ne`, `Matrix.mulVec_sub`, `Nat.cast_zero`
- Mathlib.Order (4): `LT.lt.le`, `le_of_not_gt`, `lt_of_lt_of_le`, `not_le`

The proof also uses 160 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
