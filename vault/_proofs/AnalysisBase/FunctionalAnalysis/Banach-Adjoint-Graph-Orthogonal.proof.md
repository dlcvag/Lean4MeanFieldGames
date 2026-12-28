---
note: "Banach-Adjoint-Graph-Orthogonal"
lean_digest: "sha256:abf31f3ce9d60b499c871b965434256e86245f24d09491cd1ae0b4dfe9932cb7"
---

<!-- generated:start -->
# Proof of Graph of the Banach-space adjoint as an annihilator

The record of the Lean proof of [[Banach-Adjoint-Graph-Orthogonal]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.mem_banachAdjoint_graph_iff`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`
- `AnalysisBase.FunctionalAnalysis.banachAdjoint_graph_skewSwap_eq_orthogonalBilin`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Banach-Adjoint]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Submodule.ext`, `Submodule.mem_map`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `sub_eq_zero_of_eq`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.LinearAlgebra (3): `LinearPMap.mem_graph`, `LinearPMap.mem_graph_iff`, `Submodule.mem_orthogonalBilin`
- Mathlib.Topology (5): `ContinuousLinearMap.comp_inl_add_comp_inr`, `ContinuousLinearMap.coprod.congr_simp`, `ContinuousLinearMap.coprodEquiv_apply`, `ContinuousLinearMap.coprod_apply`, `ContinuousLinearMap.ext`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
