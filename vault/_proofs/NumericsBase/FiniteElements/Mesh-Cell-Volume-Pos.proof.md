---
note: "Mesh-Cell-Volume-Pos"
lean_digest: "sha256:d493f53116872439196f2db834d249d82de9ebf2e3e75b77ace5b62db4dd1120"
---

<!-- generated:start -->
# Proof of Positive Volume of Mesh Cells

The record of the Lean proof of [[Mesh-Cell-Volume-Pos]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.volume_cell_pos`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Interior-Nonempty]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (2): `IsOpen.measure_pos`, `MeasureTheory.measure_mono`
- Mathlib.Order (1): `LT.lt.trans_le`
- Mathlib.Topology (2): `interior_subset`, `isOpen_interior`

The proof also uses 29 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
