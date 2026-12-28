---
note: "Caratheodory-Measurable-Version"
lean_digest: "sha256:ce7791ac108a5b6753506684fef401b0f05bf4281445843a967b07bed9adf6dd"
---

<!-- generated:start -->
# Proof of Measurable version of a Carathéodory function

The record of the Lean proof of [[Caratheodory-Measurable-Version]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_measurable_ae_eq_of_caratheodory`, in `AnalysisBase.Lp.CaratheodoryVersion`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (4): `Set.mem_union`, `Set.mem_univ`, `Set.piecewise_eq_of_mem`, `Set.piecewise_eq_of_notMem`
- Mathlib.MeasureTheory (15): `AEMeasurable.ae_eq_mk`, `AEMeasurable.measurable_mk`, `Measurable.comp`, `Measurable.piecewise`, `MeasureTheory.ae_iff`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.measurableSet_toMeasurable`, `MeasureTheory.measurable_uncurry_of_continuous_of_measurable`, `MeasureTheory.measure_biUnion_null_iff`, `MeasureTheory.measure_toMeasurable`, `MeasureTheory.measure_union_null`, `MeasureTheory.subset_toMeasurable`, `measurable_const`, `measurable_of_tendsto_metrizable`, `measurable_swap`
- Mathlib.Order (4): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `Set.mem_iUnion`
- Mathlib.Topology (7): `Continuous.tendsto`, `Dense.closure_eq`, `TopologicalSpace.exists_countable_dense`, `continuous_const`, `mem_closure_iff_seq_limit`, `tendsto_const_nhds`, `tendsto_pi_nhds`

The proof also uses 72 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
