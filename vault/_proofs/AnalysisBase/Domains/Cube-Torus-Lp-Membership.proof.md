---
note: "Cube-Torus-Lp-Membership"
lean_digest: "sha256:ce60c113123acdd8dbbbd82dff8089872d5be24fa9846a0ebbc8a779db5f91d6"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer preserves $L^p$ membership

The record of the Lean proof of [[Cube-Torus-Lp-Membership]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_memLp_iff`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (1): `UnitAddTorus.measurePreserving_equivPiIoc`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.MeasureTheory (13): `MeasurableEmbedding.comp`, `MeasurableEmbedding.memLp_map_measure_iff`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ_pi'`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_congr_set`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`

The proof also uses 90 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
