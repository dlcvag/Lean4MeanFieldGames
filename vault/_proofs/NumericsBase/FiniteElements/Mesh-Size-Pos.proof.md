---
note: "Mesh-Size-Pos"
lean_digest: "sha256:9c7d7615ecf377779f4e5d21c81fad0b9a424e0fd317f63c8e1227c5f96f61a8"
---

<!-- generated:start -->
# Proof of Positivity of Global Mesh Size in Positive Dimension

The record of the Lean proof of [[Mesh-Size-Pos]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.size_pos`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Coordinate-Euclidean-Norm]]
- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell-Diameter]]
- [[Mesh-Size]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Diam-Le-Size]]
- [[Mesh-One-Le-Card]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.sum_congr`, `abs_mul_abs_self`, `sq`, `sub_ne_zero`
- Mathlib.Analysis (3): `PiLp.norm_eq_of_L2`, `WithLp.toLp_injective`, `norm_pos_iff`
- Mathlib.Data (2): `Set.Finite.bddAbove`, `Set.finite_range`
- Mathlib.LinearAlgebra (1): `AffineIndependent.injective`
- Mathlib.Order (2): `le_ciSup`, `lt_of_lt_of_le`

The proof also uses 119 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
