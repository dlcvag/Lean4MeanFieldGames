---
note: "Weak-Ball-Metrizable-Iff-Dual-Separable"
lean_digest: "sha256:838bbea3bf99ab7e4505fe39f8d80055dfb191abd95258ed919d1da25e292bf8"
---

<!-- generated:start -->
# Proof of Metrizability of the Weak Unit Ball and Dual Separability

The record of the Lean proof of [[Weak-Ball-Metrizable-Iff-Dual-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakSpace_closedBall_iff_separableSpace_strongDual`, in `AnalysisBase.FunctionalAnalysis.Separability`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Finset.sum_congr`, `Finset.univ_sum_single`, `LinearEquiv.symm_apply_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Submodule.smul_mem`, `Submodule.zero_mem`, `abs_inv`, `abs_le`, `abs_lt`, `abs_mul`, `abs_sub_comm`, `div_lt_iff₀`, `div_mul_cancel₀`, `exists_nat_gt`, `half_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_pos`, `le_abs_self`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_comm`, `mul_le_mul`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_div_pos`, `one_mul`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_zero`, `sum_apply`, `zero_apply`, `zero_le_one`
- Mathlib.Analysis (25): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.closure`, `Convex.is_linear_image`, `LinearMap.weakBilin_withSeminorms`, `NormedSpace.double_dual_bound`, `NormedSpace.isEmbedding_inclusionInDoubleDualWeak`, `Real.norm_eq_abs`, `Seminorm.finset_sup_apply_lt`, `Seminorm.mem_ball_zero`, `Submodule.convex`, `WeakDual.isCompact_closedBall`, `WeakDual.metrizable_of_isCompact`, `WithSeminorms.mem_nhds_iff`, `abs_norm`, `convex_closedBall`, `dist_zero_right`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_zero`
- Mathlib.Data (10): `Finset.countable_toSet`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Nat.cast_add_one_pos`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_iUnion`, `Set.ext`, `Set.mem_preimage`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Submodule.subset_span`
- Mathlib.Order (14): `Filter.mem_comap`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.mem_iUnion`, `le_of_not_gt`, `le_refl`, `lt_irrefl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (25): `Continuous.comp`, `Continuous.continuousAt`, `Metric.ball_mem_nhds`, `Metric.continuousAt_iff`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Set.Countable.isSeparable`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.span`, `TopologicalSpace.isSeparable_univ_iff`, `Topology.IsEmbedding.comp`, `Topology.IsEmbedding.metrizableSpace`, `Topology.IsEmbedding.of_comp_iff`, `Topology.IsEmbedding.subtypeVal`, `WeakBilin.eval_continuous`, `continuous_subtype_val`, `dist_pi_lt_iff`, `dist_self`, `isClosed_closure`, `nhds_subtype_eq_comap`, `subset_closure`

The proof also uses 357 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
