---
note: "Mesh-Translated-Cell-Intersection-Convex-Hull"
lean_digest: "sha256:ac819b54a4d08131b251c27f6243c17a1a8654e638bb124503b8d14965568604"
---

<!-- generated:start -->
# Proof of Translated Mesh Cell Intersection Equals Convex Hull of Shared Vertices

The record of the Lean proof of [[Mesh-Translated-Cell-Intersection-Convex-Hull]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.cell_inter_shift_cell_eq_convexHull`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Translated-Cells-Frontier-Intersection]]
- [[Simplex-Extreme-Points]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_comm`, `add_zero`, `neg_add_cancel_right`, `neg_ne_zero`
- Mathlib.Analysis (5): `AffineMap.image_convexHull`, `convexHull_mono`, `extremePoints_convexHull_subset`, `mem_extremePoints`, `subset_convexHull`
- Mathlib.Data (13): `Int.cast_neg`, `Int.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_congr`, `Set.image_id'`, `Set.image_inter`, `Set.image_mono`, `Set.image_subset_range`, `Set.inter_comm`, `Set.inter_self`, `Set.mem_image`, `Set.subset_inter`
- Mathlib.LinearAlgebra (3): `AffineEquiv.constVAdd_apply`, `AffineEquiv.injective`, `AffineIndependent.map'`
- Mathlib.Topology (1): `Homeomorph.injective`

The proof also uses 131 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
