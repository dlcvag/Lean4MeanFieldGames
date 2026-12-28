---
note: "Annihilator-Sum-Intersection"
lean_digest: "sha256:bcc05f08ed34b3ca95f560ee0f450aa816b3ec5db1d18a596189626e299b1e50"
---

<!-- generated:start -->
# Proof of Annihilators of Sums and Intersections of Closed Subspaces

The record of the Lean proof of [[Annihilator-Sum-Intersection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.annihilator_sum_intersection`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Submodule.smul_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `map_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (2): `Submodule.convex`, `geometric_hahn_banach_closed_point`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.orthogonalBilin_sup`, `Submodule.orthogonalBilin_sup_orthogonalBilin_le_orthogonalBilin_inf`
- Mathlib.Order (2): `le_antisymm`, `lt_irrefl`
- Mathlib.Topology (7): `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `isClosed_biInter`, `isClosed_singleton`

The proof also uses 156 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
