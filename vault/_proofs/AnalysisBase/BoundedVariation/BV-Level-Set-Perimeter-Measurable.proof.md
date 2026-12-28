---
note: "BV-Level-Set-Perimeter-Measurable"
lean_digest: "sha256:7c3c2c17bd43ca61c4c05d3e2f7345a1ab0ff4813f3e6d0dca871374a8bb1108"
---

<!-- generated:start -->
# Proof of Measurability of superlevel-set perimeter

The record of the Lean proof of [[BV-Level-Set-Perimeter-Measurable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_levelSet_perimeter_measurable`, in `AnalysisBase.BoundedVariation.Coarea`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_const_zero`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_nonneg`, `exists_rat_btwn`, `mul_le_mul_of_nonneg_right`, `one_mul`, `sub_nonneg`, `zero_apply`
- Mathlib.Analysis (8): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `fderiv_of_notMem_tsupport`, `norm_mul`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (2): `Function.Injective.countable`, `by_contra`
- Mathlib.Data (3): `Nat.cast_zero`, `Set.countable_coe_iff`, `Set.mem_preimage`
- Mathlib.MeasureTheory (20): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.indicator`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.norm`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.tendsto_integral_filter_of_dominated_convergence`, `Set.Countable.measurableSet`, `measurableSet_lt`, `measurable_const`, `measurable_of_Ioi`, `measurable_one`
- Mathlib.Order (14): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.trans`, `Set.mem_Ioi`, `Set.union_sdiff_cancel`, `lt_iSup_iff`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trichotomy`
- Mathlib.Topology (20): `Continuous.continuousAt`, `ContinuousAt.tendsto`, `ENNReal.continuous_ofReal`, `HasCompactSupport.of_support_subset_isCompact`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsOpen.subset_interior_iff`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Real.dist_eq`, `continuous_const`, `continuous_finsetSum`, `interior_subset`, `isOpen_Ioo`, `isOpen_interior`, `mem_nhdsWithin`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tsupport_comp_subset`

The proof also uses 261 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
