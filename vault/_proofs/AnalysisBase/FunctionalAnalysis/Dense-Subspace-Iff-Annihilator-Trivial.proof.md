---
note: "Dense-Subspace-Iff-Annihilator-Trivial"
lean_digest: "sha256:5afddadf00cf729917ac5d838c34a0d1a5cc697e2f35f4604486353e96553b9f"
---

<!-- generated:start -->
# Proof of Density of a Subspace via Trivial Annihilator

The record of the Lean proof of [[Dense-Subspace-Iff-Annihilator-Trivial]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.dense_subspace_iff_annihilator_eq_bot`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Submodule.mem_bot`, `Submodule.mem_top`, `Submodule.smul_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `map_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (2): `Submodule.convex`, `geometric_hahn_banach_closed_point`
- Mathlib.Basic (1): `SetLike.ext_iff`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.ext`, `Set.ext_iff`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.orthogonalBilin_bot`
- Mathlib.Order (3): `eq_bot_iff`, `le_antisymm`, `lt_irrefl`
- Mathlib.Topology (8): `ContinuousLinearMap.ext`, `IsClosed.preimage`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `dense_iff_closure_eq`, `isClosed_biInter`, `isClosed_singleton`

The proof also uses 162 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
