---
note: "Mesh-Zero-Dim-Size"
lean_digest: "sha256:c8ddd55f8dceba97c00f1daaca2d05eb33362df63b6e774cda5b08116714e835"
---

<!-- generated:start -->
# Proof of Zero-Dimensional Mesh Has Mesh Size Zero

The record of the Lean proof of [[Mesh-Zero-Dim-Size]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.size_eq_zero_of_zero`, in `NumericsBase.FiniteElements.MeshGeometry`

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

- [[Mesh-One-Le-Card]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Finset.sum_congr`, `abs_mul_abs_self`, `sq`
- Mathlib.Analysis (3): `PiLp.norm_eq_of_L2`, `WithLp.toLp_zero`, `norm_zero`
- Mathlib.Order (1): `ciSup_const`

The proof also uses 70 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
