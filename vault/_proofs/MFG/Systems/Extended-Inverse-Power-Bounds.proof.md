---
note: "Extended-Inverse-Power-Bounds"
lean_digest: "sha256:f8cabe92a4839dc4fd18cb9f8d39648e03e5b06a7831429ea5011eef6ea62cda"
---

<!-- generated:start -->
# Proof of Power bounds for the extended inverse

The record of the Lean proof of [[Extended-Inverse-Power-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Systems.extendedInverse_rpow_bounds`, in `MFG.Systems.ExtendedInverse`

## Prerequisites

### Used in the statement

- [[Extended-Inverse]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Extended-Inverse-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_le_add`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `div_eq_mul_inv`, `div_nonneg`, `div_one`, `div_pos`, `inv_anti₀`, `inv_pos_of_pos`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `lt_add_one`, `mul_assoc`, `mul_comm`, `mul_inv`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_div`, `neg_le_abs`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (9): `Real.inv_rpow`, `Real.mul_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_neg`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (23): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_Ici`, `StrictMonoOn.injOn`, `eq_or_lt_of_le`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_eq_left`, `max_eq_right`, `ne_of_gt`, `not_bddAbove_iff`

The proof also uses 252 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
