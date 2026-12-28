---
note: "Cube-Torus-AE-Predicates"
lean_digest: "sha256:25c81e57c4cfbcdddbeb467801700a6f7ccd520f24f4790705313952845273bc"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer preserves almost-everywhere predicates

The record of the Lean proof of [[Cube-Torus-AE-Predicates]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_ae_iff`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (1): `UnitAddTorus.measurePreserving_equivPiIoc`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.MeasureTheory (13): `MeasurableEmbedding.ae_map_iff`, `MeasurableEmbedding.comp`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ_pi'`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_congr_set`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`

The proof also uses 87 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
