---
note: "Projected-Gradient-Descent-Step"
lean_digest: "sha256:bea34c66e6cb747eab89bafa984443636849266cf2f9e7f468ac3b164a4876a7"
---

<!-- generated:start -->
# Proof of Projected Gradient Descent Step

The record of the Lean proof of [[Projected-Gradient-Descent-Step]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.projected_gradient_descent_step`, in `AnalysisBase.Convex.ProjectedGradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Real.ringHom_apply`, `add_sub_cancel`, `add_zero`, `div_one`, `le_of_mul_le_mul_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_mul`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pow`, `one_smul`, `pow_one`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_right_comm`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (25): `ContinuousLinearMap.le_opNorm`, `HasDerivAt.comp_sub_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `Real.norm_of_nonneg`, `hasDerivAt_id`, `hasDerivAt_pow`, `image_le_of_deriv_right_le_deriv_boundary`, `inner_neg_right`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_sub_left`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_image_sub_le_of_norm_deriv_right_le_segment`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (5): `LE.le.trans`, `Set.Ico_subset_Icc_self`, `le_of_not_gt`, `le_rfl`, `ne_of_gt`
- Mathlib.Topology (1): `ContinuousAt.continuousWithinAt`

The proof also uses 327 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
