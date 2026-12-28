---
note: "Caratheodory-AE-Sections-Of-Product"
lean_digest: "sha256:0e697ef90620a09474555a6af6af72f5c508f686c60e3b99482defef24137c09"
---

<!-- generated:start -->
# Proof of Sections of a function measurable for a product measure

The record of the Lean proof of [[Caratheodory-AE-Sections-Of-Product]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.aemeasurable_section_of_aemeasurable_prod`, in `AnalysisBase.Lp.CaratheodoryVersion`

## Prerequisites

### Used in the statement

- [[Mathlib-Measure-Prod]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (14): `AEMeasurable.ae_eq_mk`, `AEMeasurable.measurable_mk`, `Measurable.comp`, `MeasurableSet.compl`, `MeasureTheory.Measure.ae_ae_comm`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.ae_iff`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.measurableSet_toMeasurable`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_toMeasurable`, `MeasureTheory.subset_toMeasurable`, `aemeasurable_of_tendsto_metrizable_ae'`, `measurable_prodMk_right`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (4): `ContinuousWithinAt.tendsto`, `mem_closure_iff_nhds`, `mem_closure_iff_seq_limit`, `tendsto_nhdsWithin_iff`

The proof also uses 33 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
