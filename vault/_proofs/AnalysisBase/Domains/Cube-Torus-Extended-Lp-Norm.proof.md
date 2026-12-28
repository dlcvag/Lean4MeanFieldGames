---
note: "Cube-Torus-Extended-Lp-Norm"
lean_digest: "sha256:3b480e5cc7094f3b1b495a3fcff5c7880135bb577d9f08b26be0e743ff5deb41"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer preserves extended $L^p$ norms

The record of the Lean proof of [[Cube-Torus-Extended-Lp-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_eLpNorm`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (1): `UnitAddTorus.measurePreserving_equivPiIoc`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.MeasureTheory (13): `MeasurableEmbedding.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.univ_pi'`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_congr_set`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`

The proof also uses 88 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
