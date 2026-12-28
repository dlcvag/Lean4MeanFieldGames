---
note: "Mesh-AE-Unique-Cell-Interior"
lean_digest: "sha256:3e575aec5b49dc7f48cd44fda74c2932b75dfb1e1429937343dfb6e96b4fba4f"
---

<!-- generated:start -->
# Proof of Almost-Everywhere Unique Cell Interior Membership

The record of the Lean proof of [[Mesh-AE-Unique-Cell-Interior]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.ae_existsUnique_mem_interior_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Frontier-Null]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Set.disjoint_left`
- Mathlib.MeasureTheory (5): `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_mono_null`, `measurableSet_Icc`
- Mathlib.Order (1): `Set.mem_iUnion`
- Mathlib.Topology (1): `subset_closure`

The proof also uses 48 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
