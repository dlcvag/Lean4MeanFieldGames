---
note: "Eberlein-Smulian-Reflexive"
lean_digest: "sha256:de048ef1bb405e458c851ba6ffa1654b4c71802003035aa9cf0793bab33f492a"
---

<!-- generated:start -->
# Proof of Eberlein–Šmulian reflexivity criterion

The record of the Lean proof of [[Eberlein-Smulian-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.reflexive_of_forall_bounded_exists_subseq_weakly_tendsto`, in `AnalysisBase.FunctionalAnalysis.EberleinSmulian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `Finset.sum_congr`, `Finset.univ_sum_single`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Submodule.add_mem`, `Submodule.smul_mem`, `Submodule.sub_mem`, `Submodule.zero_mem`, `abs_add_le`, `abs_inv`, `abs_le`, `abs_mul`, `abs_sub_comm`, `abs_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_pos`, `exists_nat_gt`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `le_abs_self`, `le_inv_mul_iff₀'`, `lt_inv_mul_iff₀'`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_div_le_one_div_of_le`, `one_div_pos`, `one_mul`, `smul_apply`, `smul_eq_mul`, `smul_inv_smul₀`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `sum_apply`, `zero_apply`, `zero_le_one`
- Mathlib.Analysis (23): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.closure`, `Convex.is_linear_image`, `Real.norm_eq_abs`, `Submodule.convex`, `abs_norm`, `convex_closedBall`, `dist_eq_norm`, `dist_zero_right`, `geometric_hahn_banach_closed_point`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_inv`, `norm_le_insert'`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (18): `Finset.coe_subset`, `Finset.image_subset_iff`, `Finset.insert_subset_insert`, `Finset.mem_image`, `Finset.mem_image_of_mem`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_union`, `Finset.mem_union_right`, `Finset.subset_insert`, `Finset.subset_union_left`, `Nat.cast_add_one_pos`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_iUnion₂`, `Set.mem_insert`, `Set.mem_insert_of_mem`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `Submodule.span_induction`, `Submodule.span_le`, `Submodule.span_mono`, `Submodule.subset_span`
- Mathlib.Order (18): `Filter.eventually_atTop`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `LT.lt.trans_le`, `StrictMono.id_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_max_le_left`, `le_of_max_le_right`, `le_of_not_gt`, `le_refl`, `lt_irrefl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `monotone_nat_of_le_succ`, `not_le`
- Mathlib.Topology (15): `IsClosed.preimage`, `IsCompact.elim_nhds_subcover`, `Metric.ball_mem_nhds`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `dist_pi_lt_iff`, `isClosed_closure`, `isCompact_sphere`, `subset_closure`, `tendsto_nhds_unique`

The proof also uses 362 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
