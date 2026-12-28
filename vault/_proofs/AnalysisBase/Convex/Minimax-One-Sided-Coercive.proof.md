---
note: "Minimax-One-Sided-Coercive"
lean_digest: "sha256:e69691978b9a0b3d516e4a69ce26a50b3c5155a97d84c1cb8b89d56f6cb9b63e"
---

<!-- generated:start -->
# Proof of One-sided coercive minimax theorem in reflexive spaces

The record of the Lean proof of [[Minimax-One-Sided-Coercive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.minimax_min_sup_of_coercive_left`, in `AnalysisBase.Convex.MinimaxCoercive`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Affine-Minorant-Exists]]
- [[Closed-Convex-Bounded-Weakly-Compact]]
- [[Convex-Weak-LSC]]
- [[Eberlein-Smulian-Sequential]]
- [[Mazur-Tail]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `LinearEquiv.symm_apply_apply`, `Nat.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_mul`, `add_zero`, `div_le_one_of_le₀`, `div_lt_iff₀`, `div_pos`, `le_abs_self`, `le_mul_of_one_le_right`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `one_mul`, `sq_nonneg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (19): `ConcaveOn.neg`, `ConcaveOn.quasiconcaveOn`, `ContinuousLinearMap.le_opNorm`, `Convex.inter`, `Convex.linear_image`, `Convex.toWeakSpace_closure`, `ConvexOn.convex_le`, `ConvexOn.quasiconvexOn`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `continuous_norm`, `convexHull_min`, `convex_closedBall`, `dist_zero_right`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (16): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_toReal`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.ext`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.range_subset_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (37): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Iic_bot`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `StrictMono.comp`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `iInf_le`, `iInf₂_le`, `iSup₂_iInf₂_le_iInf₂_iSup₂`, `iSup₂_le`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iInf₂`, `le_iSup₂`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_top_of_le_ne_top`, `not_le`, `top_le_iff`
- Mathlib.Topology (32): `Bornology.IsBounded.subset`, `Continuous.continuousAt`, `Continuous.mul`, `Continuous.neg`, `Continuous.pow`, `ContinuousAt.continuousWithinAt`, `Filter.Tendsto.add`, `Filter.Tendsto.liminf_eq`, `Filter.Tendsto.mul`, `Iio_mem_nhds`, `IsClosed.closure_eq`, `IsClosed.inter`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `IsGLB.mem_closure`, `LowerSemicontinuousOn.mono`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall`, `Sion.exists_isSaddlePointOn`, `UpperSemicontinuousOn.mono`, `continuous_const`, `eventually_gt_nhds`, `eventually_lt_nhds`, `isClosed_closure`, `isClosed_empty`, `isClosed_univ`, `lowerSemicontinuousOn_iff_preimage_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`, `mem_closure_iff_seq_limit`, `tendsto_const_nhds`, `upperSemicontinuousOn_iff_preimage_Ici`

The proof also uses 425 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
