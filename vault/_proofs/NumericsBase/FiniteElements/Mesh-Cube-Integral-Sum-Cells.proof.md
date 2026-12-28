---
note: "Mesh-Cube-Integral-Sum-Cells"
lean_digest: "sha256:2f35846f554037a70ae897f3731c5143ec6cab78565c76c5646ab364da99449f"
---

<!-- generated:start -->
# Proof of Bochner Integral over the Unit Cube as Sum over Mesh Cells

The record of the Lean proof of [[Mesh-Cube-Integral-Sum-Cells]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.FiniteElements.Mesh.setIntegral_Icc_eq_sum_cell`, in `NumericsBase.FiniteElements.MeshGeometry`

## Prerequisites

### Used in the statement

- [[Integer-Lattice-Shift]]
- [[Mathlib-Integral]]
- [[Simplex-Hull]]
- [[Periodic-Simplicial-Mesh]]
- [[Mesh-Cell]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Mesh-Cell-Frontier-Null]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (2): `Set.iUnion_mono`, `Set.subset_iUnion`
- Mathlib.MeasureTheory (10): `IsOpen.measurableSet`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_iUnion`, `MeasureTheory.Measure.sum_fintype`, `MeasureTheory.ae_eq_set`, `MeasureTheory.integral_finsetSum_measure`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_mono_null`
- Mathlib.Order (2): `Set.mem_iUnion`, `Set.sdiff_eq_empty`
- Mathlib.Topology (3): `interior_subset`, `isOpen_interior`, `subset_closure`

The proof also uses 62 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
