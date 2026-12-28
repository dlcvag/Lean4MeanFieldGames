---
note: "Fredholm-Solvability-Annihilators"
lean_digest: "sha256:6b697c7d3ce8aa9b6830dfdb202e6faff5a936a3a7bdcc1b5b2b27343d24b220"
---

<!-- generated:start -->
# Proof of Fredholm Solvability via Annihilators for Primal and Adjoint Operators

The record of the Lean proof of [[Fredholm-Solvability-Annihilators]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.range_smul_id_sub_eq_orthogonalBilin_ker`, in `AnalysisBase.FunctionalAnalysis.CompactComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `LinearMap.mem_ker`, `LinearMap.mem_range`, `LinearMap.surjective_rangeRestrict`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.ext`, `Submodule.mem_bot`, `abs_of_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_pos_of_pos`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `smul_apply`, `smul_inv_smul₀`, `smul_sub`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero`, `zero_add`, `zero_apply`, `zero_ne_one`
- Mathlib.Analysis (22): `ContinuousLinearMap.exists_preimage_norm_le`, `ContinuousLinearMap.isStrictMap_isClosed_range_iff_restrict`, `ContinuousLinearMap.le_opNorm`, `Filter.Tendsto.norm`, `FiniteDimensional.of_isCompactOperator_id`, `IsCompactOperator.image_closedBall_subset_compact`, `IsCompactOperator.restrict`, `IsCompactOperator.smul`, `RCLike.norm_ofReal`, `RCLike.ofReal_eq_zero`, `Submodule.ClosedComplemented.of_finiteDimensional`, `antilipschitzWith_iff_exists_mul_le_norm`, `exists_dual_vector`, `exists_extension_norm_eq`, `mem_closedBall_zero_iff`, `norm_inv`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `squeeze_zero_norm`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Submodule.Quotient.mk_eq_zero`, `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.mem_orthogonalBilin`
- Mathlib.Order (8): `Disjoint.eq_bot`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_antisymm`, `tendsto_natCast_atTop_atTop`
- Mathlib.RingTheory (2): `Submodule.FG.cofg_of_isCompl`, `Submodule.FG.of_finite`
- Mathlib.Topology (24): `AntilipschitzWith.isClosedEmbedding`, `Continuous.tendsto`, `ContinuousLinearMap.coe_coe`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_smulₛₗ`, `ContinuousLinearMap.comp_sub`, `ContinuousLinearMap.domRestrict_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_iff`, `ContinuousLinearMap.id_apply`, `ContinuousLinearMap.isClosed_ker`, `ContinuousLinearMap.precomp_apply`, `ContinuousLinearMap.uniformContinuous`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `IsClosed.mem_of_tendsto`, `IsCompact.tendsto_subseq`, `Submodule.ClosedComplemented.exists_isTopCompl`, `Submodule.IsTopCompl.isClosed`, `Submodule.IsTopCompl.symm`, `Topology.IsEmbedding.isStrictMap`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_unique`

The proof also uses 279 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
