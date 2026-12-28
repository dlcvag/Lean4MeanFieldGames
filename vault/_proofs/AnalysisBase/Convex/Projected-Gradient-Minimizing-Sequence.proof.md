---
note: "Projected-Gradient-Minimizing-Sequence"
lean_digest: "sha256:9403cafdd8d281b34568415b69c792c3c66222f2797e508f0b71f730412d07d9"
---

<!-- generated:start -->
# Proof of Projected Gradient Minimizing Sequence

The record of the Lean proof of [[Projected-Gradient-Minimizing-Sequence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.projected_gradient_minimizing_sequence`, in `AnalysisBase.Convex.ProjectedGradient`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Projected-Gradient-Descent-Step]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (45): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_range_sub'`, `Real.ringHom_apply`, `add_sub_cancel`, `add_zero`, `div_lt_iff₀`, `div_one`, `div_pos`, `exists_nat_gt`, `inv_mul_le_iff₀`, `le_div_iff₀`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg`, `neg_sub`, `neg_zero`, `nsmul_eq_mul`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (28): `ContinuousLinearMap.le_opNorm`, `HasDerivAt.comp_sub_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivAt.tendsto_slope_zero_right`, `Real.norm_of_nonneg`, `hasDerivAt_id`, `hasDerivAt_pow`, `image_le_of_deriv_right_le_deriv_boundary`, `inner_add_left`, `inner_add_right`, `inner_neg_left`, `inner_neg_right`, `inner_smul_left`, `inner_sub_left`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_image_sub_le_of_norm_deriv_right_le_segment`, `norm_nonneg`, `norm_smul`, `norm_sub_sq_real`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Data (8): `Finset.card_range`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.forall_mem_range`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (15): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.Ico_subset_Icc_self`, `antitone_nat_of_succ_le`, `ciInf_le`, `csInf_le`, `le_antisymm`, `le_ciInf`, `le_csInf`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `ne_of_gt`
- Mathlib.Topology (4): `ContinuousAt.continuousWithinAt`, `Ioo_mem_nhdsGT`, `le_of_tendsto`, `tendsto_atTop_ciInf`

The proof also uses 409 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
