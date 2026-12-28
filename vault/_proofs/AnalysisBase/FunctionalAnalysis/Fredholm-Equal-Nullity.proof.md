---
note: "Fredholm-Equal-Nullity"
lean_digest: "sha256:5a024a1674b6b9bc5e172c425ef4173114c739123d76eab0fb4fe24059423e12"
---

<!-- generated:start -->
# Proof of Equality of Primal and Dual Fredholm Nullities

The record of the Lean proof of [[Fredholm-Equal-Nullity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.finiteDimensional_and_finrank_ker_smul_id_sub_eq`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Fredholm-Solvability-Annihilators]]
- [[Schauder-Compact-Adjoint-Normed]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `LinearMap.congr_fun`, `LinearMap.ext`, `LinearMap.ext_iff`, `LinearMap.index_eq_finrank_sub`, `LinearMap.index_id`, `LinearMap.ker_eq_bot`, `LinearMap.mem_ker`, `LinearMap.mem_range`, `LinearMap.range.congr_simp`, `Right.add_pos_of_nonneg_of_pos`, `SMulCommClass.symm`, `Submodule.ext`, `Submodule.mem_bot`, `abs_of_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_pos_of_pos`, `map_add`, `map_inv₀`, `map_one`, `map_zero`, `mul_comm`, `one_ne_zero`, `one_smul`, `smul_apply`, `smul_inv_smul₀`, `smul_sub`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero`, `sub_zero`, `zero_add`, `zero_ne_one`, `zero_smul`
- Mathlib.Analysis (18): `ContinuousLinearMap.index_continuousOn_isFredholm`, `ContinuousLinearMap.isStrictMap_isClosed_range_iff_restrict`, `Filter.Tendsto.norm`, `FiniteDimensional.of_isCompactOperator_id`, `IsCompactOperator.image_closedBall_subset_compact`, `IsCompactOperator.restrict`, `IsCompactOperator.smul`, `RCLike.continuous_ofReal`, `RCLike.norm_ofReal`, `Submodule.ClosedComplemented.of_finiteDimensional`, `antilipschitzWith_iff_exists_mul_le_norm`, `mem_closedBall_zero_iff`, `norm_inv`, `norm_ne_zero_iff`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `squeeze_zero_norm`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Set.image_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (5): `FiniteDimensional.of_injective`, `LinearMap.finrank_le_finrank_of_injective`, `Submodule.ker_liftQ_eq_bot'`, `Submodule.mem_orthogonalBilin`, `Subspace.dual_finrank_eq`
- Mathlib.Order (9): `Disjoint.eq_bot`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_antisymm`, `le_of_eq`, `tendsto_natCast_atTop_atTop`
- Mathlib.RingTheory (2): `Submodule.FG.cofg_of_isCompl`, `Submodule.FG.of_finite`
- Mathlib.Topology (28): `AntilipschitzWith.isClosedEmbedding`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.tendsto`, `ContinuousLinearMap.coe_coe`, `ContinuousLinearMap.comp_smulₛₗ`, `ContinuousLinearMap.domRestrict_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.id_apply`, `ContinuousLinearMap.isClosed_ker`, `ContinuousLinearMap.precomp_apply`, `ContinuousLinearMap.uniformContinuous`, `ContinuousOn.comp_continuous`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `IsPreconnected.image`, `IsPreconnected.subsingleton`, `Submodule.ClosedComplemented.exists_isTopCompl`, `Submodule.IsTopCompl.isClosed`, `Submodule.IsTopCompl.symm`, `Topology.IsEmbedding.isStrictMap`, `continuous_const`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_unique`

The proof also uses 341 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
