---
note: "Compact-Self-Adjoint-Eigenbasis"
lean_digest: "sha256:fc90e437888114dec660b4c08ea0863ee286c645ef2233035c118b593eb214de"
---

<!-- generated:start -->
# Proof of Hilbert Basis of Eigenvectors for Compact Self-Adjoint Operators

The record of the Lean proof of [[Compact-Self-Adjoint-Eigenbasis]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.compact_selfAdjoint_has_hilbertBasis_of_eigenvectors`, in `AnalysisBase.FunctionalAnalysis.SpectralCompact`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Submodule.eq_bot_iff`, `Submodule.mem_iInf`, `abs_of_nonneg`, `abs_one`, `add_lt_add`, `neg_eq_zero`, `neg_neg_of_pos`, `sq_lt_sq`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (12): `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`, `HilbertBasis.coe_mkOfOrthogonalEqBot`, `HilbertBasis.hasSum_repr`, `HilbertBasis.orthonormal`, `IsSelfAdjoint.isSymmetric`, `LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`, `Orthonormal.ne_zero`, `Submodule.iInf_orthogonal`, `dist_eq_norm`, `exists_hilbertBasis`, `norm_sub_sq_real`, `real_inner_comm`
- Mathlib.Data (6): `Function.onFun.eq_1`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_coe_iff`, `Set.disjoint_left`, `Subtype.range_coe`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Submodule.subset_span`
- Mathlib.Order (1): `Set.mem_iUnion`
- Mathlib.Topology (11): `ContinuousLinearMap.hasSum`, `HasSum.unique`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Pairwise.countable_of_isOpen_disjoint`, `Submodule.subtypeL_apply`, `dist_comm`, `dist_nonneg`, `dist_triangle`, `hasSum_zero`

The proof also uses 280 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
