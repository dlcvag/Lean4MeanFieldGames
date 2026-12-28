---
note: "Interval-Distributional-BV-And-Normalized-Representative"
lean_digest: "sha256:ffc9ac78524b15d0e1b6a537c948ab1d518b62aff77afa4fbdb5439c6d58f19b"
---

<!-- generated:start -->
# Proof of Normalized representatives of BV functions on an interval

The record of the Lean proof of [[Interval-Distributional-BV-And-Normalized-Representative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.interval_derivative_iff_normalized`, in `AnalysisBase.BoundedVariation.IntervalRepresentative`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_le_sum`, `abs_le`, `abs_of_nonneg`, `add_le_add`, `add_zero`, `mul_one`, `neg_eq_zero`, `neg_zero`, `one_mul`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `zero_le`
- Mathlib.Analysis (22): `BoundedVariationOn.integrable`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_deriv_one`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.tsupport_normed_eq`, `HasCompactSupport.deriv`, `HasCompactSupport.exists_bound_of_continuous`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiff_const`, `contDiff_infty_iff_deriv`, `edist_add_add_le`, `enorm_zero`, `tsupport_deriv_subset`
- Mathlib.Basic (1): `ENNReal.add_lt_top`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_comm`, `Set.mem_singleton_iff`, `Set.subset_univ`, `Set.union_subset`
- Mathlib.MeasureTheory (73): `BoundedVariationOn.variation_vectorMeasure_Ici_le`, `BoundedVariationOn.variation_vectorMeasure_Iic_le`, `BoundedVariationOn.variation_vectorMeasure_Ioo_right`, `BoundedVariationOn.vectorMeasure_Icc`, `BoundedVariationOn.vectorMeasure_Iic`, `BoundedVariationOn.vectorMeasure_singleton`, `BoundedVariationOn.vectorMeasure_univ`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `HasCompactSupport.integral_Ioi_deriv_eq`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.continuousWithinAt_Ici_primitive_Ioi`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.SignedMeasure.apply_eq_posPart_real_sub_negPart_real`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.VectorMeasure.Integrable.sub_vectorMeasure`, `MeasureTheory.VectorMeasure.ext_of_Icc`, `MeasureTheory.VectorMeasure.ext_of_generateFrom`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.of_compl`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.measureReal_compl`, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_of_measure_compl_eq_zero`, `MeasureTheory.measure_union_null`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `borel_eq_generateFrom_Iic`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`, `isPiSystem_Iic`, `measurableSet_Ici`, `measurableSet_Iic`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_le`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (34): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Frequently.and_eventually`, `Filter.Frequently.mono`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `Filter.eventually_le_atBot`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.false`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.not_ge`, `LT.lt.trans_le`, `Monotone.monotoneOn`, `Ne.lt_top`, `Set.Iic_subset_Iic`, `Set.Ioi_subset_Ici_self`, `Set.compl_Ioi`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `iInf₂_le_of_le`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `not_lt_of_ge`
- Mathlib.Topology (53): `BoundedVariationOn.exists_tendsto_right`, `BoundedVariationOn.tendsto_leftLim`, `Continuous.continuousAt`, `ContinuousAt.add`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.ext_ring`, `ContinuousWithinAt.add`, `ContinuousWithinAt.congr`, `ContinuousWithinAt.leftLim_eq`, `ContinuousWithinAt.mono`, `ContinuousWithinAt.rightLim_eq`, `ContinuousWithinAt.sub`, `Dense.open_subset_closure_inter`, `Filter.Tendsto.add_const`, `Filter.Tendsto.limUnder_eq`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isGreatest`, `IsCompact.exists_isLeast`, `IsCompact.union`, `IsOpen.mem_nhds`, `Metric.mem_closedBall`, `MonotoneOn.boundedVariationOn`, `closure_Ioi`, `closure_minimal`, `continuousAt_const`, `continuousAt_iff_continuous_left'_right'`, `continuousWithinAt_const`, `eVariationOn.congr`, `eVariationOn.eVariationOn_rightLim_le`, `eVariationOn.eq_1`, `eVariationOn.eq_zero_iff`, `eVariationOn.sum_le`, `edist_add_right`, `edist_neg_neg`, `frequently_nhdsWithin_iff`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isClosed_closure`, `isCompact_singleton`, `isOpen_Ioi`, `isOpen_Ioo`, `leftLim_eq_of_tendsto`, `mem_closure_iff_frequently`, `mem_nhdsWithin_of_mem_nhds`, `nhdsWithin_inter_of_mem`, `tendsto_const_nhds`, `tendsto_nhds_unique_of_frequently_eq`, `tendsto_rightLim_of_tendsto`, `tsupport_mul_subset_right`, `tsupport_sub`

The proof also uses 430 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
