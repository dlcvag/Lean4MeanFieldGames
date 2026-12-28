---
note: "BV-Loc-Lebesgue-Decomposition"
lean_digest: "sha256:4b69dff38a84d464f51860ed8b5282108f70de4becff2c04715f04bd1ea2eacb"
---

<!-- generated:start -->
# Proof of Lebesgue decomposition of the derivative of a function of locally bounded variation

The record of the Lean proof of [[BV-Loc-Lebesgue-Decomposition]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bvLoc_lebesgue_decomposition`, in `AnalysisBase.BoundedVariation.StructureTheorem`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_nonneg`, `add_zero`, `div_pos`, `exists_nat_ge`, `lt_add_one`, `mul_le_of_le_one_right`, `one_div_lt`, `zero_add`
- Mathlib.Analysis (2): `norm_smul`, `norm_zero`
- Mathlib.Basic (1): `ENNReal.toReal_nonneg`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Set.Subset.antisymm`, `Set.iUnion_subset`, `Set.iUnion_union`, `Set.mem_singleton`, `Set.singleton_subset_iff`
- Mathlib.MeasureTheory (36): `Measurable.aemeasurable`, `Measurable.ennreal_toReal`, `Measurable.norm`, `Measurable.stronglyMeasurable`, `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Measure.AbsolutelyContinuous.trans`, `MeasureTheory.Measure.absolutelyContinuous_of_le`, `MeasureTheory.Measure.haveLebesgueDecomposition_add`, `MeasureTheory.Measure.measurable_rnDeriv`, `MeasureTheory.Measure.mutuallySingular_singularPart`, `MeasureTheory.Measure.restrict_add`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.rnDeriv_lt_top`, `MeasureTheory.Measure.setLIntegral_rnDeriv_le`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.indicator`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.smul`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.lintegral_eq_zero_iff`, `MeasureTheory.locallyIntegrableOn_iff`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_union_le`, `MeasureTheory.restrict_withDensity`, `MeasureTheory.setIntegral_indicator`, `MeasureTheory.withDensity_absolutelyContinuous`, `integral_withDensity_eq_integral_toReal_smul`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (16): `Eq.le`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.ne`, `LT.lt.trans`, `Set.mem_iUnion`, `Set.union_compl_self`, `bot_le`, `compl_compl`, `le_antisymm`, `le_max_left`, `le_max_right`, `lt_of_le_of_lt`, `not_lt`
- Mathlib.Topology (11): `Bornology.IsBounded.subset_closedBall`, `IsCompact.diff`, `IsCompact.exists_thickening_subset_open`, `IsCompact.isBounded`, `IsOpen.isLocallyClosed`, `Metric.closedBall_subset_closedBall`, `Metric.isOpen_thickening`, `Metric.mem_thickening_iff`, `Metric.self_subset_thickening`, `dist_comm`, `isCompact_singleton`

The proof also uses 209 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
