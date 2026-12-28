---
note: "Numerical-Range-Convex"
lean_digest: "sha256:67b6dc82c52250ec3685561861fd3b8a100110331814439714f45c3d9e4ec7a7"
---

<!-- generated:start -->
# Proof of Convexity of the numerical range (Toeplitz–Hausdorff theorem)

The record of the Lean proof of [[Numerical-Range-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.convex_numericalRange`, in `AnalysisBase.FunctionalAnalysis.NumericalRangeConvex`

## Prerequisites

### Used in the statement

- [[Numerical-Range]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Even.pow_nonneg`, `add_nonneg`, `add_smul`, `add_zero`, `div_one`, `div_self`, `eq_neg_of_add_eq_zero_right`, `even_two_mul`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_smul_smul₀`, `map_add`, `map_one`, `mul_assoc`, `mul_inv_cancel_left₀`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_smul`, `one_apply_eq_self`, `one_mul`, `one_ne_zero`, `one_pow`, `one_smul`, `pow_ne_zero`, `smul_apply`, `smul_neg`, `smul_smul`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (20): `CStarModule.inner_op_smul_left`, `Complex.conj_mul'`, `Complex.normSq_eq_norm_sq`, `Complex.norm_real`, `Continuous.norm`, `RCLike.real_smul_eq_coe_smul`, `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_pos`, `inner_add_left`, `inner_add_right`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_smul_right`, `inner_sub_right`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`
- Mathlib.Basic (13): `Complex.conj_ofReal`, `Complex.ext`, `Complex.mul_im`, `Complex.mul_re`, `Complex.normSq_mk`, `Complex.ofReal_add`, `Complex.ofReal_div`, `Complex.ofReal_inv`, `Complex.ofReal_mul`, `Complex.ofReal_pow`, `Complex.ofReal_re`, `Complex.ofReal_sub`, `Complex.real_smul`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (6): `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`
- Mathlib.Topology (14): `Continuous.add`, `Continuous.continuousOn`, `Continuous.div`, `Continuous.fun_add`, `Continuous.fun_mul`, `Continuous.fun_pow`, `Continuous.pow`, `Continuous.smul`, `Continuous.sub`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_sub_left`, `intermediate_value_Icc`

The proof also uses 363 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
