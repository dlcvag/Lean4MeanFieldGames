---
note: "Closable-Operator-Sequential-Criterion"
lean_digest: "sha256:cf29047b63c2cd8f2b5fc90e9dad143d6e64352c5101f42d69fa85392c5dfa9f"
---

<!-- generated:start -->
# Proof of Closable operators over the reals: least closed extension and sequential criterion

The record of the Lean proof of [[Closable-Operator-Sequential-Criterion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isClosable_iff_exists_least_closed_extension`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`
- `AnalysisBase.FunctionalAnalysis.isClosable_iff_tendsto_eq_zero`, in `AnalysisBase.FunctionalAnalysis.UnboundedAdjoint`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.LinearAlgebra (6): `LinearPMap.graph_fst_eq_zero_snd`, `LinearPMap.le_graph_of_le`, `LinearPMap.le_of_le_graph`, `LinearPMap.mem_graph`, `LinearPMap.mem_graph_iff`, `Submodule.toLinearPMap_graph_eq`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`
- Mathlib.Topology (11): `Continuous.tendsto`, `Filter.Tendsto.prodMk_nhds`, `LinearPMap.IsClosable.closure_isClosed`, `LinearPMap.IsClosable.graph_closure_eq_closure_graph`, `LinearPMap.isClosable_iff_exists_closed_extension`, `LinearPMap.le_closure`, `Submodule.topologicalClosure_minimal`, `continuous_fst`, `continuous_snd`, `mem_closure_iff_seq_limit`, `mem_closure_of_tendsto`

The proof also uses 83 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
