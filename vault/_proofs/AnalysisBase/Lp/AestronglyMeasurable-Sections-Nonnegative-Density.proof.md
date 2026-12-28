---
note: "AestronglyMeasurable-Sections-Nonnegative-Density"
lean_digest: "sha256:8d96fb151d0d791cf61d80615a2956088dd4713a1b0ecf16cedc6788f0b63bbb"
---

<!-- generated:start -->
# Proof of Measurable sections at every nonnegative density

The record of the Lean proof of [[AestronglyMeasurable-Sections-Nonnegative-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.aestronglyMeasurable_sections_nonnegative_density`, in `AnalysisBase.Lp.CaratheodoryComposition`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `abs_of_pos`, `lt_add_of_pos_right`, `sub_pos`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (8): `MeasurableEmbedding.comap_apply`, `MeasureTheory.AEStronglyMeasurable.prodMk_right`, `MeasureTheory.IsFiniteMeasureOnCompacts.comap'`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.Measure.measure_Ioo_pos`, `MeasureTheory.measure_mono`, `Topology.IsClosedEmbedding.measurableEmbedding`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (8): `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_trans`, `lt_of_not_ge`
- Mathlib.Topology (6): `Continuous.tendsto`, `Metric.isOpen_iff`, `NNReal.continuous_coe`, `NNReal.isClosedEmbedding_coe`, `Real.dist_eq`, `mem_closure_iff_seq_limit`

The proof also uses 211 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
