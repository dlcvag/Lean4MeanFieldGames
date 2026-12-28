---
note: "Regularized-Norm-Power-Hessian-Bound"
lean_digest: "sha256:82fb030d75cd51227969bba56455035d4314f855ac2b4e77e4b8e4fc93c70363"
---

<!-- generated:start -->
# Proof of Hessian bound for a regularized power of the norm

The record of the Lean proof of [[Regularized-Norm-Power-Hessian-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.rpow_norm_eps_hessian_bound`, in `AnalysisBase.Convex.TraceSquareInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_nonneg`, `div_eq_inv_mul`, `div_nonneg`, `div_one`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `smul_apply`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (19): `Continuous.norm`, `ContinuousLinearMap.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add_const`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.rpow_const`, `HasFDerivAt.smul`, `HasStrictFDerivAt.hasFDerivAt`, `Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `abs_real_inner_le_norm`, `hasStrictFDerivAt_norm_sq`, `innerSL_apply_apply`, `real_inner_comm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (7): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (9): `Continuous.add_const`, `Continuous.comp'`, `Continuous.continuousAt`, `Continuous.fun_pow`, `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.ext`, `IsOpen.mem_nhds`, `continuous_id'`, `isOpen_Ioi`

The proof also uses 359 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
