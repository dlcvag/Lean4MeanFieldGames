---
note: "Extragradient-Linear-Convergence"
lean_digest: "sha256:a3b4d0e8bc52d9191378266bd3f6c915cfdb8f11cdba8b2210bd0f06725f314f"
---

<!-- generated:start -->
# Proof of Linear convergence of the extragradient method

The record of the Lean proof of [[Extragradient-Linear-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.Extragradient.linear_convergence`, in `AnalysisBase.Monotone.Extragradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Even.pow_nonneg`, `add_le_add`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_one`, `even_two_mul`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pow`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_add_mul_le_pow`, `one_lt_inv₀`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_le_pow_left₀`, `pow_nonneg`, `pow_pos`, `pow_succ`, `pow_succ'`, `pow_zero`, `smul_sub`, `sq`, `sq_nonneg`, `starRingEnd_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`, `zero_add`
- Mathlib.Analysis (21): `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_mul`, `Real.sqrt_one`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `abs_real_inner_le_norm`, `inner_neg_left`, `inner_smul_left`, `inner_sub_left`, `norm_add_sq_real`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_sub_sq_real`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Data (4): `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_zero`
- Mathlib.Order (18): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (3): `Filter.Tendsto.const_mul`, `gt_mem_nhds`, `squeeze_zero`

The proof also uses 324 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
