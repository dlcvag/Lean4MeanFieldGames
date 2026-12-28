---
note: "Cube-Torus-Bochner-Integral"
lean_digest: "sha256:02db2dea26652a3df90b75e25f2a6e0d2fe544bbde2a922781d883997f1e9955"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer preserves Bochner integrals

The record of the Lean proof of [[Cube-Torus-Bochner-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_integral`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (1): `UnitAddTorus.measurePreserving_equivPiIoc`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.MeasureTheory (13): `MeasurableEmbedding.comp`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ_pi'`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.MeasurePreserving.integral_comp`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`

The proof also uses 87 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
