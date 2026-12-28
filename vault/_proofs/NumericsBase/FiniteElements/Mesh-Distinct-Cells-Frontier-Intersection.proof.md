---
note: "Mesh-Distinct-Cells-Frontier-Intersection"
lean_digest: "sha256:62fcb73e431bafe122daa7352cbda11cf7602f3100105df26556284e3052ba92"
---

<!-- generated:start -->
# Proof of Intersection of Distinct Mesh Cells Lies in Their Frontiers

The record of the Lean proof of [[Mesh-Distinct-Cells-Frontier-Intersection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.cell_inter_cell_eq_frontier_inter`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Compact]]
- [[Mesh-Cell-Convex]]
- [[Mesh-Cell-Interior-Nonempty]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `Convex.closure_interior_eq_closure_of_nonempty_interior`
- Mathlib.Data (4): `Set.Subset.antisymm`, `Set.disjoint_left`, `Set.disjoint_right`, `Set.inter_subset_inter`
- Mathlib.Order (1): `LE.le.trans_eq`
- Mathlib.Topology (7): `Disjoint.closure_left`, `Disjoint.closure_right`, `IsClosed.closure_eq`, `IsCompact.isClosed`, `frontier_subset_closure`, `isOpen_interior`, `subset_closure`

The proof also uses 62 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
