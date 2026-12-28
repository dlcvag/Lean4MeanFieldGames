---
note: "Banach-Adjoint-Bidual-Reflexive"
lean_digest: "sha256:7da56bf6f0f0001259783090ffe690561e2e5d52563ab62be6545fe9d977b3d2"
---

<!-- generated:start -->
# Proof of Density of $D(A^*)$ and bidual identity $A^{**} = A$ on reflexive spaces

The record of the Lean proof of [[Banach-Adjoint-Bidual-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.banachAdjoint_domain_dense_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjointReflexive`
- `AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_graph_eq`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjointReflexive`
- `AnalysisBase.FunctionalAnalysis.banachAdjoint_bidual_eq`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjointReflexive`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Banach-Adjoint]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Banach-Adjoint-Graph-Orthogonal]]
- [[Dense-Subspace-Iff-Annihilator-Trivial]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Prod.mk_sub_mk`, `Submodule.eq_bot_iff`, `Submodule.ext`, `Submodule.mem_map`, `Submodule.smul_mem`, `Submodule.sub_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `map_zero`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `smul_eq_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`
- Mathlib.Analysis (3): `LinearIsometry.injective`, `Submodule.convex`, `geometric_hahn_banach_closed_point`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (5): `LinearPMap.graph_fst_eq_zero_snd`, `LinearPMap.mem_domain_of_mem_graph`, `LinearPMap.mem_graph`, `LinearPMap.mem_graph_iff`, `Submodule.le_orthogonalBilin_flip_orthogonalBilin`
- Mathlib.Order (2): `le_antisymm`, `lt_irrefl`
- Mathlib.Topology (8): `ContinuousLinearMap.comp_inl_add_comp_inr`, `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `isClosed_biInter`, `isClosed_singleton`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
