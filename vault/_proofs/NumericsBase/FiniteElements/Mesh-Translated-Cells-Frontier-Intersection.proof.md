---
note: "Mesh-Translated-Cells-Frontier-Intersection"
lean_digest: "sha256:28044ee3b29db62670ebea62df7a631edabb5e11790f9f6bfc16fdd26baf3cdb"
---

<!-- generated:start -->
# Proof of Intersection of Translated Mesh Cells Lies in Their Frontiers

The record of the Lean proof of [[Mesh-Translated-Cells-Frontier-Intersection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_frontier_inter`, in `NumericsBase.FiniteElements.MeshGeometry`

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

- Mathlib.Algebra (9): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_of_pos`, `add_comm`, `add_sub_cancel_left`, `add_zero`, `half_lt_self`, `half_pos`, `sub_sub_cancel_left`
- Mathlib.Analysis (7): `AffineMap.image_convexHull`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `convex_convexHull`, `dist_eq_norm`, `norm_neg`, `norm_zero`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Data (12): `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.Subset.antisymm`, `Set.disjoint_left`, `Set.disjoint_right`, `Set.image_congr`, `Set.image_id'`, `Set.inter_subset_inter`, `Set.subset_iUnion`
- Mathlib.LinearAlgebra (1): `AffineEquiv.constVAdd_apply`
- Mathlib.Order (4): `LE.le.trans_eq`, `LT.lt.le`, `lt_of_le_of_lt`, `lt_of_not_ge`
- Mathlib.Topology (13): `Disjoint.closure_left`, `Disjoint.closure_right`, `Homeomorph.image_interior`, `Homeomorph.isClosed_image`, `IsClosed.closure_eq`, `IsCompact.isClosed`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `frontier_subset_closure`, `interior_mono`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `subset_closure`

The proof also uses 296 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
