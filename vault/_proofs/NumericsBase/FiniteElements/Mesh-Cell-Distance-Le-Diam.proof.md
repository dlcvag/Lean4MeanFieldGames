---
note: "Mesh-Cell-Distance-Le-Diam"
lean_digest: "sha256:9cffce6555bcad0266e8f6912f08dbb8187874e86a51dc1d54020cb866a8ef54"
---

<!-- generated:start -->
# Proof of Euclidean Distance in a Mesh Cell Bounded by Cell Diameter

The record of the Lean proof of [[Mesh-Cell-Distance-Le-Diam]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.euclideanNorm_sub_le_diam`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Coordinate-Euclidean-Norm]]
- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]
- [[Mesh-Cell-Diameter]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.sum_congr`, `abs_mul_abs_self`, `map_sub`, `sq`
- Mathlib.Analysis (8): `Convex.linear_preimage`, `PiLp.norm_eq_of_L2`, `WithLp.addEquiv_symm_apply`, `WithLp.linearEquiv_symm_apply`, `convexHull_min`, `convex_closedBall`, `dist_eq_norm`, `norm_sub_rev`
- Mathlib.Data (3): `Set.Finite.bddAbove`, `Set.ext`, `Set.finite_range`
- Mathlib.Order (1): `le_ciSup`

The proof also uses 104 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
