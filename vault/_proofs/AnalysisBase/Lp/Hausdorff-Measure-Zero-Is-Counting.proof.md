---
note: "Hausdorff-Measure-Zero-Is-Counting"
lean_digest: "sha256:5d72493f1a9901247580fbf66137b5601b8401a4fc4a13da33767f1d6ac75369"
---

<!-- generated:start -->
# Proof of Zero-dimensional Hausdorff measure equals counting measure

The record of the Lean proof of [[Hausdorff-Measure-Zero-Is-Counting]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hausdorffMeasure_zero_eq_count`, in `AnalysisBase.Lp.HausdorffBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Finset.sum_congr`, `Finset.sum_const`, `exists_nat_ge`, `mul_one`, `nsmul_eq_mul`
- Mathlib.Basic (2): `ENNReal.eq_top_of_forall_nnreal_le`, `NNReal.coe_natCast`
- Mathlib.Data (3): `Set.Finite.coe_toFinset`, `Set.Infinite.exists_subset_card_eq`, `Set.ext`
- Mathlib.MeasureTheory (6): `MeasureTheory.Measure.count_apply_finite`, `MeasureTheory.Measure.count_apply_infinite`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.hausdorffMeasure_zero_singleton`, `MeasureTheory.measure_biUnion_finset`, `MeasureTheory.measure_mono`

The proof also uses 81 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
