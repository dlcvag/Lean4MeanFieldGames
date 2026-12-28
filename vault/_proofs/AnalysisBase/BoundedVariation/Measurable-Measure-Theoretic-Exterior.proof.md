---
note: "Measurable-Measure-Theoretic-Exterior"
lean_digest: "sha256:cd15ea24ae3d57faa1d5dfd2d102f66a8fa1efaeda6905bbd9048de5b2f69a8a"
---

<!-- generated:start -->
# Proof of Borel measurability of the measure-theoretic exterior

The record of the Lean proof of [[Measurable-Measure-Theoretic-Exterior]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.measurableSet_measureTheoreticExterior`, in `AnalysisBase.BoundedVariation.MeasureTheoreticBoundary`

## Prerequisites

### Used in the statement

- [[Measure-Theoretic-Exterior]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `inv_pos_of_pos`, `inv_pow`, `mul_le_mul'`, `pow_le_pow_of_le_one`, `pow_pos`, `pow_succ`, `two_pos`, `zero_le_two`
- Mathlib.Analysis (2): `finrank_euclideanSpace_fin`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Basic (6): `ENNReal.div_le_iff_le_mul`, `ENNReal.div_mul_cancel`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pow`, `ENNReal.pow_ne_top`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Nat.find_min`, `Nat.find_spec`, `Set.ext`, `Set.inter_comm`, `Set.inter_subset_inter_left`
- Mathlib.MeasureTheory (14): `IsClosed.measurableSet`, `Measurable.div_const`, `MeasurableSet.inter`, `MeasureTheory.Measure.addHaar_closedBall_center`, `MeasureTheory.Measure.addHaar_closedBall_mul_of_pos`, `MeasureTheory.Measure.measure_toMeasurable_inter_of_sfinite`, `MeasureTheory.measurableSet_toMeasurable`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_mono`, `Metric.measure_closedBall_pos`, `measurableSet_closedBall`, `measurableSet_tendsto`, `measurable_measure_prodMk_left`, `measurable_snd`
- Mathlib.Order (16): `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_Iio`, `Set.mem_Ioi`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_lt`, `not_lt`
- Mathlib.Topology (12): `Continuous.dist`, `ENNReal.Tendsto.const_mul`, `ENNReal.tendsto_nhds_zero`, `Metric.closedBall_subset_closedBall`, `continuous_const`, `continuous_fst`, `continuous_snd`, `isClosed_le`, `isOpen_Iio`, `mem_nhdsWithin`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_order`

The proof also uses 342 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
