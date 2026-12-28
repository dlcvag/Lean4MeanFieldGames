---
note: "Scorza-Dragoni"
lean_digest: "sha256:8199b740703a08b27f4f6df2b02e4c80ecca49e3a259f354365a8cbc314a1889"
---

<!-- generated:start -->
# Proof of The Scorza–Dragoni theorem

The record of the Lean proof of [[Scorza-Dragoni]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.scorza_dragoni`, in `AnalysisBase.Lp.CaratheodoryFunctions`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_le_add`, `add_pos'`, `add_zero`, `div_pos`, `mul_one`, `pow_one`
- Mathlib.Analysis (1): `ENNReal.exists_pos_sum_of_countable'`
- Mathlib.Basic (4): `ENNReal.add_lt_add`, `ENNReal.ofReal_add`, `ENNReal.ofReal_pos`, `not_and_or`
- Mathlib.Data (7): `Set.Countable.to_subtype`, `Set.ext`, `Set.inter_subset_left`, `Set.mem_compl_iff`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_union`
- Mathlib.MeasureTheory (8): `ContinuousMap.measurable_iff_eval`, `IsOpen.measurableSet`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_isClosed_sdiff_lt`, `MeasurableSet.inter`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`
- Mathlib.Order (10): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iInter`, `Set.mem_iUnion`, `Set.sdiff_subset`, `le_of_lt`, `le_refl`, `ne_of_gt`, `ne_top_of_le_ne_top`
- Mathlib.Topology (14): `Continuous.comp_continuousOn`, `ContinuousOn.prodMap`, `ENNReal.summable`, `ENNReal.tsum_add`, `IsClosed.inter`, `IsClosed.union`, `IsCompact.of_isClosed_subset`, `Summable.tsum_le_tsum`, `TopologicalSpace.IsTopologicalBasis.continuousOn_iff`, `TopologicalSpace.countable_countableBasis`, `TopologicalSpace.isBasis_countableBasis`, `TopologicalSpace.isOpen_of_mem_countableBasis`, `continuousOn_id`, `isClosed_iInter`

The proof also uses 222 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
