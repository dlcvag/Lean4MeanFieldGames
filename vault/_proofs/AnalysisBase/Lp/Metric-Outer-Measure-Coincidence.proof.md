---
note: "Metric-Outer-Measure-Coincidence"
lean_digest: "sha256:25569b9426215ecd99a74569e70c6d37e882fe9fa543dea7a390a9e1e82c8c43"
---

<!-- generated:start -->
# Proof of Coincidence of an outer measure with its metric outer measure

The record of the Lean proof of [[Metric-Outer-Measure-Coincidence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.mkMetric'_eq_boundedBy_of_class_cover`, in `AnalysisBase.Lp.MetricOuterMeasureCoincidence`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `CharP.cast_eq_zero`, `add_le_add`, `one_pos`
- Mathlib.Analysis (1): `ENNReal.exists_pos_sum_of_countable`
- Mathlib.Basic (4): `ENNReal.coe_ne_zero`, `ENNReal.exists_inv_nat_lt`, `ENNReal.inv_zero`, `ENNReal.le_of_forall_pos_le_add`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.eq_empty_or_nonempty`, `Set.iUnion_empty`, `Set.iUnion_mono`
- Mathlib.MeasureTheory (7): `MeasureTheory.OuterMeasure.boundedBy_apply`, `MeasureTheory.OuterMeasure.boundedBy_le`, `MeasureTheory.OuterMeasure.mkMetric'.le_pre`, `MeasureTheory.OuterMeasure.mkMetric'.pre_le`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`
- Mathlib.Order (17): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `iInf_congr_Prop`, `iInf_of_isEmpty`, `iInf_pos`, `iSup_congr_Prop`, `iSup_pos`, `iSup₂_le`, `le_antisymm`, `le_iInf₂`, `le_iSup₂_of_le`, `le_of_lt`, `le_refl`, `ne_top_of_le_ne_top`, `sInf_empty`
- Mathlib.Topology (6): `ENNReal.le_tsum`, `ENNReal.tsum_add`, `ENNReal.tsum_le_tsum`, `Metric.ediam_empty`, `tsum_congr`, `tsum_zero`

The proof also uses 99 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
