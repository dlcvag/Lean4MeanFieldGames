---
note: "Mesh-Cube-LIntegral-Sum-Cells"
lean_digest: "sha256:43c63528fba813aaf77408d7222dfb069a1f1c571f7502b585fad3397062fca1"
---

<!-- generated:start -->
# Proof of Lower Lebesgue Integral over the Unit Cube as Sum over Mesh Cells

The record of the Lean proof of [[Mesh-Cube-LIntegral-Sum-Cells]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.setLIntegral_Icc_eq_sum_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Mathlib-Lintegral]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Frontier-Null]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Set.iUnion_mono`
- Mathlib.MeasureTheory (9): `IsOpen.measurableSet`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_iUnion`, `MeasureTheory.Measure.sum_fintype`, `MeasureTheory.ae_eq_set`, `MeasureTheory.lintegral_finsetSum_measure`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_mono_null`
- Mathlib.Order (2): `Set.mem_iUnion`, `Set.sdiff_eq_empty`
- Mathlib.Topology (3): `interior_subset`, `isOpen_interior`, `subset_closure`

The proof also uses 55 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
