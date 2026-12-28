---
note: "Annihilator-Biorthogonal-Closure"
lean_digest: "sha256:1d10e000363fd99f744d338a916d8ed58260c2993cd73c86a9bba1b0debdb582"
---

<!-- generated:start -->
# Proof of Biorthogonal Closure of Subspaces and Dual Subspaces

The record of the Lean proof of [[Annihilator-Biorthogonal-Closure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.annihilator_biorthogonal_closure`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `LinearEquiv.injective`, `Submodule.mem_comap`, `Submodule.mem_map`, `Submodule.smul_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `map_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (3): `LinearMap.dualEmbedding_surjective`, `Submodule.convex`, `geometric_hahn_banach_closed_point`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.mem_orthogonalBilin`
- Mathlib.Order (3): `Set.mem_iInter`, `le_antisymm`, `lt_irrefl`
- Mathlib.Topology (7): `IsClosed.preimage`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `WeakDual.eval_continuous`, `isClosed_biInter`, `isClosed_singleton`

The proof also uses 212 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
