---
note: "Extragradient-Dual-Extrapolation"
lean_digest: "sha256:31eb3fa2171e80eecf1def9ea00c6000b65779f4ae13c95dae35cecac7a32a3d"
---

<!-- generated:start -->
# Proof of Dual extrapolation inequality in an inner product space

The record of the Lean proof of [[Extragradient-Dual-Extrapolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.Extragradient.dual_extrapolation`, in `AnalysisBase.Monotone.Extragradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_range_sub`, `Finset.sum_range_sub'`, `add_zero`, `div_eq_mul_inv`, `div_nonneg`, `div_one`, `inv_mul_cancel₀`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pow`, `neg_eq_zero`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_smul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_sub_cancel`, `sub_sub_cancel_left`, `zero_add`
- Mathlib.Analysis (7): `Real.norm_of_nonneg`, `inner_smul_right`, `inner_sub_right`, `norm_neg`, `norm_smul`, `norm_sub_sq_real`, `real_inner_comm`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (4): `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `ne_of_gt`

The proof also uses 250 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
