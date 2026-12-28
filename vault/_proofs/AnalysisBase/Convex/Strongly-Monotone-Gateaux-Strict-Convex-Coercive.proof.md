---
note: "Strongly-Monotone-Gateaux-Strict-Convex-Coercive"
lean_digest: "sha256:1e7ea97e812b2a43e57dd1d27466c8ac3a5bbcfdf18af075c9b132e9d96560b5"
---

<!-- generated:start -->
# Proof of Strict Convexity, Lower Semicontinuity, and Coercivity from Strong Monotonicity

The record of the Lean proof of [[Strongly-Monotone-Gateaux-Strict-Convex-Coercive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strictConvexOn_lsc_coercive_of_strongly_monotone_deriv`, in `AnalysisBase.Convex.Uzawa`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (40): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_nonneg`, `abs_of_pos`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_nonneg`, `div_one`, `half_pos`, `le_of_mul_le_mul_left`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `smul_eq_mul`, `sq_lt_sq`, `sq_nonneg`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_le_two`, `zero_smul`
- Mathlib.Analysis (22): `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.add`, `HasDerivAt.comp_sub_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.sub`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `convex_Icc`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `monotoneOn_of_deriv_nonneg`, `norm_smul`, `norm_sub_norm_le`, `norm_sub_pos_iff`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_or_nonempty`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (13): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `le_max_left`, `le_max_of_le_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (11): `Continuous.add`, `Continuous.comp`, `Continuous.continuousWithinAt`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousWithinAt.tendsto`, `continuous_const`, `continuous_id`, `eventually_gt_nhds`, `interior_Icc`, `self_mem_nhdsWithin`

The proof also uses 411 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
