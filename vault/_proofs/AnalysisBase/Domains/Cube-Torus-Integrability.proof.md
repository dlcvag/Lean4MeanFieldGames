---
note: "Cube-Torus-Integrability"
lean_digest: "sha256:d7d8df72e133a3c4fe1e28dd4c376760dafd32d77d4a8521b359fb4ad69d1f32"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer preserves integrability

The record of the Lean proof of [[Cube-Torus-Integrability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_integrable_iff`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (1): `UnitAddTorus.measurePreserving_equivPiIoc`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.MeasureTheory (13): `MeasurableEmbedding.comp`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ_pi'`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`

The proof also uses 88 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
