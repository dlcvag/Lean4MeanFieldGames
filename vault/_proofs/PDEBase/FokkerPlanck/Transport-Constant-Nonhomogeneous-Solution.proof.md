---
note: "Transport-Constant-Nonhomogeneous-Solution"
lean_digest: "sha256:9eb4ea8bcd80b9494d893e13d58622d934359571cb8a9e80fbea580c4b787c86"
---

<!-- generated:start -->
# Proof of Nonhomogeneous constant-coefficient transport equation solution

The record of the Lean proof of [[Transport-Constant-Nonhomogeneous-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.transport_nonhomogeneous_solution`, in `PDEBase.FokkerPlanck.TransportConstant`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `add_apply`, `add_halves`, `add_le_add`, `add_lt_add`, `add_lt_add_of_le_of_lt`, `add_lt_add_of_lt_of_le`, `add_sub_add_left_eq_sub`, `add_sub_cancel_left`, `add_zero`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `lt_div_iff₀`, `map_neg`, `map_sub`, `map_zero`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `one_zsmul`, `smul_apply`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_smul`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (45): `Asymptotics.isLittleO_iff`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffOn.add`, `ContinuousLinearMap.hasFDerivAt`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.fun_sub`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_add`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasFDerivWithinAt.hasFDerivAt`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn`, `contDiffOn_zero`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `convex_ball`, `dist_eq_norm`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivWithinAt_iff_isLittleO`, `mem_ball_zero_iff`, `norm_add_le`, `norm_le_insert'`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Data (8): `Finset.eq_empty_or_nonempty`, `Finset.exists_min_image`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_of_empty`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (9): `ContinuousLinearMap.intervalIntegral_apply`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_const`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (33): `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iUnion`, `Set.uIcc.eq_1`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_eq_left`, `max_eq_right`, `max_lt`, `max_lt_iff`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (29): `Continuous.comp_continuousOn`, `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.prodMk`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.smul`, `ContinuousOn.sub`, `IsCompact.elim_nhds_subcover`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.continuousWithinAt_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `continuous_snd`, `dist_self`, `dist_triangle`, `inter_mem_nhdsWithin`, `isOpen_lt`

The proof also uses 455 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
