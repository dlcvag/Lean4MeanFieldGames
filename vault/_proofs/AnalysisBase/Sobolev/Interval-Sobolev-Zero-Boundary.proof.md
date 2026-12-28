---
note: "Interval-Sobolev-Zero-Boundary"
lean_digest: "sha256:36dfc57fc0b3cbbf7fa73786c64ca6f1797ff1a0d7d4c45d3d08bd5d84012fa4"
---

<!-- generated:start -->
# Proof of Characterization of $W_0^{1,p}(a, b)$ by vanishing endpoint values

The record of the Lean proof of [[Interval-Sobolev-Zero-Boundary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_sobolev_zero_boundary`, in `AnalysisBase.Sobolev.IntervalCalculus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Function.support_mul_subset_right`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `add_halves`, `add_le_add`, `add_zero`, `div_le_one_of_le₀`, `div_nonneg`, `div_one`, `div_pos`, `half_pos`, `mul_comm`, `mul_eq_zero`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_add`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (46): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.le_one`, `ContDiffBump.nonneg'`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_eq`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_ne_top_of_nonneg`, `Filter.Tendsto.norm`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le`, `Real.norm_eq_abs`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `enorm_ne_top`, `enorm_one`, `norm_add_le`, `norm_le_zero_iff`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_zero`, `squeeze_zero_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (11): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.toReal_zero`, `ENNReal.zero_ne_top`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`
- Mathlib.MeasureTheory (72): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_indicator_const_le`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_le`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.measure_union_le`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (40): `Eq.le`, `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_max_of_lt_right`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (39): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousOn.mono`, `ContinuousOn.sub`, `ENNReal.Tendsto.mul_const`, `ENNReal.continuousAt_toReal`, `ENNReal.continuous_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_const`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `le_of_tendsto_of_tendsto'`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_mul_subset_left`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 430 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
