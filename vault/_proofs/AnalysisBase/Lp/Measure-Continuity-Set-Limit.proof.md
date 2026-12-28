---
note: "Measure-Continuity-Set-Limit"
lean_digest: "sha256:6001101c56b96ef13c778a7b399fa43eea5f99d2d0ed39796e503c4802e02154"
---

<!-- generated:start -->
# Proof of Continuity of a Measure Along a Convergent Sequence of Sets

The record of the Lean proof of [[Measure-Continuity-Set-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.tendsto_measure_of_liminf_eq_limsup`, in `AnalysisBase.Lp.MeasureComplements`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Set.indicator_le_indicator_of_subset`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `zero_le`
- Mathlib.Data (1): `Set.subset_iUnion`
- Mathlib.MeasureTheory (6): `Measurable.indicator`, `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence`, `measurable_const`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr'`, `Filter.limsup_eq_iInf_iSup_of_nat`, `Filter.mem_liminf_iff_eventually_mem`, `Filter.mem_limsup_iff_frequently_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `lt_top_iff_ne_top`
- Mathlib.Topology (1): `tendsto_const_nhds`

The proof also uses 59 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
