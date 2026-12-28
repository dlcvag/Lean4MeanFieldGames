---
note: "AestronglyMeasurable-Nemytskii-Euclidean"
lean_digest: "sha256:aea21d95236c57dcc7ef886211a95201807e049bde75810b8a1f8d1e9dbe5436"
---

<!-- generated:start -->
# Proof of Measurable Euclidean Caratheodory composition

The record of the Lean proof of [[AestronglyMeasurable-Nemytskii-Euclidean]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.aestronglyMeasurable_nemytskii_euclidean`, in `AnalysisBase.Lp.CaratheodoryComposition`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Finset.sum_eq_single`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`
- Mathlib.Analysis (2): `PiLp.continuous_ofLp`, `PiLp.continuous_toLp`
- Mathlib.MeasureTheory (13): `AEMeasurable.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Finset.aestronglyMeasurable_fun_sum`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.SimpleFunc.measurableSet_fiber`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.tendsto_approx`, `aemeasurable_pi_iff`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (3): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (3): `Continuous.comp`, `Continuous.tendsto`, `continuous_apply`

The proof also uses 88 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
