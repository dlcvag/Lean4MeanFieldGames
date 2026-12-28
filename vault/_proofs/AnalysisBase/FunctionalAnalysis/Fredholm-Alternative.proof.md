---
note: "Fredholm-Alternative"
lean_digest: "sha256:297db6a65e702bc1efdbf14e45adb21c92dd03d76a2f5ee0b2df62b69ef66456"
---

<!-- generated:start -->
# Proof of Fredholm Alternative for Compact Operators

The record of the Lean proof of [[Fredholm-Alternative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.fredholm_alternative`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Schauder-Compact-Adjoint]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `LinearMap.congr_fun`, `LinearMap.ext`, `LinearMap.ext_iff`, `LinearMap.index_eq_finrank_sub`, `LinearMap.index_id`, `LinearMap.ker_eq_bot`, `LinearMap.mem_ker`, `LinearMap.mem_range`, `LinearMap.range_eq_top`, `Right.add_pos_of_nonneg_of_pos`, `SMulCommClass.symm`, `Submodule.ext`, `Submodule.mem_bot`, `Submodule.smul_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_pos_of_pos`, `map_add`, `map_zero`, `mul_comm`, `one_smul`, `smul_eq_mul`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_apply`, `zero_ne_one`, `zero_smul`
- Mathlib.Analysis (19): `ContinuousLinearMap.index_continuousOn_isFredholm`, `ContinuousLinearMap.isStrictMap_isClosed_range_iff_restrict`, `Filter.Tendsto.norm`, `FiniteDimensional.of_isCompactOperator_id`, `IsCompactOperator.image_closedBall_subset_compact`, `IsCompactOperator.restrict`, `IsCompactOperator.smul`, `Submodule.ClosedComplemented.of_finiteDimensional`, `Submodule.convex`, `antilipschitzWith_iff_exists_mul_le_norm`, `geometric_hahn_banach_closed_point`, `mem_closedBall_zero_iff`, `norm_inv`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_smul_inv_norm`, `norm_zero`, `squeeze_zero_norm`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_univ`, `Set.mem_preimage`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (9): `FiniteDimensional.of_injective`, `LinearMap.finrank_le_finrank_of_injective`, `Module.finrank_zero_iff`, `Submodule.Quotient.subsingleton_iff`, `Submodule.finrank_eq_zero`, `Submodule.ker_liftQ_eq_bot'`, `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.mem_orthogonalBilin`, `Subspace.dual_finrank_eq`
- Mathlib.Order (11): `Disjoint.eq_bot`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.le`, `Set.mem_iInter`, `StrictMono.tendsto_atTop`, `le_antisymm`, `le_of_eq`, `lt_irrefl`, `tendsto_natCast_atTop_atTop`
- Mathlib.RingTheory (2): `Submodule.FG.cofg_of_isCompl`, `Submodule.FG.of_finite`
- Mathlib.Topology (38): `AntilipschitzWith.isClosedEmbedding`, `Continuous.continuousOn`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.coe_coe`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_sub`, `ContinuousLinearMap.domRestrict_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_iff`, `ContinuousLinearMap.id_apply`, `ContinuousLinearMap.isClosed_ker`, `ContinuousLinearMap.precomp_apply`, `ContinuousLinearMap.uniformContinuous`, `ContinuousOn.comp_continuous`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `IsClosed.mem_of_tendsto`, `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `IsCompact.tendsto_subseq`, `IsPreconnected.image`, `IsPreconnected.subsingleton`, `Submodule.ClosedComplemented.exists_isTopCompl`, `Submodule.IsTopCompl.isClosed`, `Submodule.IsTopCompl.symm`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `Topology.IsEmbedding.isStrictMap`, `continuous_const`, `continuous_id`, `isClosed_biInter`, `isClosed_singleton`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_unique`

The proof also uses 382 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
