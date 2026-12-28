---
note: "Positive-Operator-Series-Of-Squares"
lean_digest: "sha256:738399fc42cb52d1d10dfdf9c0adeaafc16feed169cb09cdb4ff0ba83ccfa420"
---

<!-- generated:start -->
# Proof of Series-of-Squares Representation of a Positive Operator

The record of the Lean proof of [[Positive-Operator-Series-Of-Squares]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_real_polynomial_tendsto_sum_sq`, in `AnalysisBase.FunctionalAnalysis.PositiveOperators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `Algebra.algebraMap_eq_smul_one`, `Finset.smul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_range_succ`, `IsSelfAdjoint.one`, `IsSelfAdjoint.star_eq`, `IsSelfAdjoint.sub`, `Polynomial.aeval_C`, `Polynomial.aeval_X`, `Polynomial.map_C`, `Polynomial.map_X`, `Polynomial.map_mul`, `Polynomial.map_pow`, `Polynomial.map_sub`, `Polynomial.map_zero`, `inv_mul_cancel_left₀`, `inv_nonneg`, `map_mul`, `map_one`, `map_pow`, `map_sub`, `map_sum`, `map_zero`, `mul_apply_eq_comp`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_sub`, `neg_zero`, `one_apply_eq_self`, `one_mul`, `one_smul`, `smul_apply`, `smul_mul_assoc`, `smul_pow`, `smul_smul`, `sq`, `sq_nonneg`, `sub_apply`, `sub_mul`, `sub_self`, `sub_zero`, `sum_apply`, `two_ne_zero`, `zero_add`, `zero_apply`, `zero_pow`
- Mathlib.Analysis (28): `ContinuousLinearMap.IsPositive.add`, `ContinuousLinearMap.IsPositive.adjoint_conj`, `ContinuousLinearMap.IsPositive.isSelfAdjoint`, `ContinuousLinearMap.IsPositive.re_inner_nonneg_left`, `ContinuousLinearMap.IsPositive.smul_of_nonneg`, `ContinuousLinearMap.isPositive_def'`, `ContinuousLinearMap.isPositive_one`, `ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.reApplyInnerSelf_apply`, `ContinuousLinearMap.star_eq_adjoint`, `RCLike.algebraMap_eq_ofReal`, `RCLike.conj_ofReal`, `RCLike.ofReal_nonneg`, `RCLike.re_le_norm`, `RCLike.re_ofReal_mul`, `Real.continuous_sqrt`, `Real.sq_sqrt`, `Real.sqrt_sq`, `Real.sqrt_zero`, `inner_self_eq_norm_sq`, `inner_smul_left`, `inner_sub_left`, `norm_inner_le_norm`, `norm_nonneg`, `norm_pos_iff`, `sum_inner`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (5): `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`
- Mathlib.Topology (6): `Continuous.tendsto`, `Filter.Tendsto.const_smul`, `Filter.Tendsto.sub`, `Summable.tendsto_atTop_zero`, `summable_of_sum_range_le`, `tendsto_const_nhds`

The proof also uses 296 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
