---
note: "Extragradient-Ergodic-Rate"
lean_digest: "sha256:e331c5f55fe8d6079e89bbcfe149e737019e365836382b03cd7ce2b61aa845b2"
---

<!-- generated:start -->
# Proof of Ergodic rate of the extragradient method

The record of the Lean proof of [[Extragradient-Ergodic-Rate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.Extragradient.ergodic_rate`, in `AnalysisBase.Monotone.Extragradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (50): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_nonpos`, `Finset.sum_range_sub`, `Finset.sum_range_sub'`, `Finset.sum_sub_distrib`, `Nat.cast_smul_eq_nsmul`, `add_le_of_nonpos_right`, `add_zero`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `div_nonneg`, `div_one`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pos_of_pos`, `le_div_iff₀`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_zero`, `nonneg_of_mul_nonneg_left`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_pos`, `smul_smul`, `smul_sub`, `sq_nonneg`, `sq_sum_le_card_mul_sum_sq`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `zero_add`, `zero_pow`
- Mathlib.Analysis (12): `Real.norm_of_nonneg`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_sq_real`, `norm_sum_le`, `norm_zero`, `real_inner_comm`
- Mathlib.Data (5): `Finset.card_range`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.Order (8): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `ne_of_gt`
- Mathlib.Topology (1): `summable_of_sum_range_le`

The proof also uses 327 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
