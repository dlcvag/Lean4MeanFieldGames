---
note: "Compact-Normal-Hilbert-Basis"
lean_digest: "sha256:c5601ff4695ffee01f3afa8aa7072b69b7bcb0be6aac4d91d4aee444641177d7"
---

<!-- generated:start -->
# Proof of Spectral decomposition of a compact normal operator on a separable complex Hilbert space

The record of the Lean proof of [[Compact-Normal-Hilbert-Basis]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_countable_hilbertBasis_eigenvectors`, in `AnalysisBase.FunctionalAnalysis.CompactNormal`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Commute.eq`, `Complex.conj_conj`, `Submodule.eq_bot_iff`, `Submodule.mem_bot`, `Submodule.mem_iInf`, `Submodule.mem_iSup_of_mem`, `Submodule.smul_mem`, `add_lt_add`, `isStarNormal_iff`, `map_sub`, `mul_comm`, `mul_eq_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_smul_comm`, `mul_sub`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_apply_eq_self`, `one_mul`, `quasispectrum_eq_spectrum_union_zero`, `smul_apply`, `smul_mul_assoc`, `smul_smul`, `smul_sub`, `star_one`, `star_sub`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_ne_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (26): `ContinuousLinearMap.adjoint_adjoint`, `ContinuousLinearMap.adjoint_inner_left`, `ContinuousLinearMap.eq_adjoint_iff`, `ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint`, `ContinuousLinearMap.opNorm_zero_iff`, `ContinuousLinearMap.star_eq_adjoint`, `HilbertBasis.coe_mkOfOrthogonalEqBot`, `HilbertBasis.hasSum_repr`, `HilbertBasis.orthonormal`, `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`, `IsCompactOperator.restrict'`, `IsStarNormal.spectralRadius_eq_nnnorm`, `OrthogonalFamily.orthonormal_sigma_orthonormal`, `Submodule.iInf_orthogonal`, `Submodule.inf_orthogonal_eq_bot`, `Submodule.mem_orthogonal`, `Submodule.mem_orthogonal'`, `dist_eq_norm`, `exists_hilbertBasis`, `inner_smul_left`, `inner_smul_right`, `nnnorm_zero`, `norm_eq_zero`, `norm_nonneg`, `norm_sub_sq`, `norm_zero`
- Mathlib.Basic (1): `ENNReal.coe_eq_zero`
- Mathlib.Data (6): `Function.onFun.eq_1`, `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_left`, `Set.ext`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Module.End.HasEigenvalue.exists_hasEigenvector`, `Module.End.mem_eigenspace_iff`, `Submodule.subset_span`
- Mathlib.Order (4): `bot_le`, `iSup₂_le`, `le_antisymm`, `le_of_lt`
- Mathlib.Topology (12): `ContinuousLinearMap.ext_iff`, `HasSum.mapL`, `HasSum.unique`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Pairwise.countable_of_isOpen_disjoint`, `Submodule.subtypeL_apply`, `dist_comm`, `dist_triangle`, `hasSum_zero`, `isClosed_eq`

The proof also uses 413 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
