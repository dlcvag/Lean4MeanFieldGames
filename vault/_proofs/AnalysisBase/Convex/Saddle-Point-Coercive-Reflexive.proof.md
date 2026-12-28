---
note: "Saddle-Point-Coercive-Reflexive"
lean_digest: "sha256:5045e3e1c57b2fbb187422d638ab5a8e0191c762abd666e94cdd12b27c89d1fa"
---

<!-- generated:start -->
# Proof of Coercive saddle-point theorem in reflexive spaces

The record of the Lean proof of [[Saddle-Point-Coercive-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_isSaddlePointOn_of_coercive`, in `AnalysisBase.Convex.MinimaxCoercive`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Closed-Convex-Bounded-Weakly-Compact]]
- [[Convex-Weak-LSC]]
- [[Eberlein-Smulian-Sequential]]
- [[Mazur-Tail]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `LinearEquiv.symm_apply_apply`, `Nat.le_ceil`, `add_mul`, `map_add`, `mul_le_mul_of_nonneg_left`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (12): `ConcaveOn.neg`, `ConcaveOn.quasiconcaveOn`, `Convex.inter`, `Convex.linear_image`, `Convex.toWeakSpace_closure`, `ConvexOn.convex_le`, `ConvexOn.quasiconvexOn`, `convexHull_min`, `convex_closedBall`, `dist_zero_right`, `mem_closedBall_zero_iff`, `norm_nonneg`
- Mathlib.Data (14): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_toReal`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.ext`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.range_subset_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (30): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Iic_bot`, `Set.Iic_top`, `Set.mem_Ici`, `Set.mem_Iic`, `StrictMono.comp`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `iInf_le`, `isSaddlePointOn_value`, `le_iInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Topology (22): `Bornology.IsBounded.subset`, `Filter.Tendsto.liminf_eq`, `IsClosed.closure_eq`, `IsClosed.inter`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `IsGLB.mem_closure`, `LowerSemicontinuousOn.mono`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall`, `Sion.exists_isSaddlePointOn`, `UpperSemicontinuousOn.mono`, `eventually_gt_nhds`, `eventually_lt_nhds`, `isClosed_closure`, `isClosed_empty`, `isClosed_univ`, `lowerSemicontinuousOn_iff_preimage_Iic`, `lowerSemicontinuous_iff_isClosed_preimage`, `mem_closure_iff_seq_limit`, `upperSemicontinuousOn_iff_preimage_Ici`

The proof also uses 360 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
