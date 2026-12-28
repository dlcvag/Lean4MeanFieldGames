---
note: "Milman-Pettis"
lean_digest: "sha256:cfa7a326d70874b28c6ea933b7ffde30409acbb661a896f50608380ff60130b4"
---

<!-- generated:start -->
# Proof of The Milman--Pettis theorem

The record of the Lean proof of [[Milman-Pettis]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.reflexive_of_uniformConvexSpace`, in `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Mathlib-Uniform-Convex-Space]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Finset.sum_congr`, `Finset.univ_sum_single`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_inv`, `abs_le`, `abs_lt`, `abs_mul`, `abs_of_neg`, `abs_of_nonneg`, `abs_sub_comm`, `div_le_one_of_le₀`, `div_lt_iff₀`, `exists_nat_gt`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `le_abs_self`, `lt_inv_mul_iff₀'`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_comm`, `mul_inv_cancel_left₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_eq_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_div_pos`, `one_mul`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sum_apply`, `zero_le_one`
- Mathlib.Analysis (23): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.closure`, `Convex.is_linear_image`, `Real.le_norm_self`, `Real.norm_eq_abs`, `abs_norm`, `continuous_norm`, `convex_closedBall`, `dist_eq_norm`, `dist_zero_right`, `exists_forall_closed_ball_dist_add_le_two_sub`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_inv`, `norm_mul`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_pos_iff`, `norm_zero`
- Mathlib.Data (7): `Finset.mem_image`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_range`, `Nat.cast_add_one_pos`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (16): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_atTop`, `LT.lt.le`, `LT.lt.trans`, `LT.lt.trans_le`, `le_of_max_le_left`, `le_of_max_le_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `not_le`, `not_lt`
- Mathlib.Topology (13): `Continuous.tendsto`, `ContinuousLinearMap.ext`, `Metric.cauchySeq_iff`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `cauchySeq_tendsto_of_complete`, `dist_pi_lt_iff`, `isClosed_closure`, `le_of_tendsto`, `subset_closure`, `tendsto_nhds_unique`

The proof also uses 314 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
