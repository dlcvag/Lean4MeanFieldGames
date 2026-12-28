---
note: "Mesh-Cell-Interior-Nonempty"
lean_digest: "sha256:d9f19bc4f1f212ef84e022a0d54b29421f53b6a4c5f9c7293554aeb7f851cddc"
---

<!-- generated:start -->
# Proof of Nonempty Interior of Mesh Cells

The record of the Lean proof of [[Mesh-Cell-Interior-Nonempty]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.interior_cell_nonempty`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `interior_convexHull_nonempty_iff_affineSpan_eq_top`
- Mathlib.Data (1): `Fintype.card_fin`
- Mathlib.LinearAlgebra (2): `AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one`, `Module.finrank_fintype_fun_eq_card`

The proof also uses 59 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
