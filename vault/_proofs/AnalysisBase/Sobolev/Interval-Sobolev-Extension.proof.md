---
note: "Interval-Sobolev-Extension"
lean_digest: "sha256:224d75e35084899e3c3af79095e815d0db1199460c2bd97e87fd34d391aa3346"
---

<!-- generated:start -->
# Proof of Sobolev Extension on a Bounded Interval

The record of the Lean proof of [[Interval-Sobolev-Extension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_sobolev_extension`, in `AnalysisBase.Sobolev.IntervalExtension`
- `AnalysisBase.Sobolev.interval_sobolev_extension_reflection`, in `AnalysisBase.Sobolev.IntervalExtension`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Function.mem_support`, `Function.support_mul_subset_right`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_lt`, `abs_of_nonneg`, `add_le_add`, `add_zero`, `div_one`, `div_pos`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_left_comm`, `mul_lt_mul_of_pos_right`, `mul_neg`, `mul_nonneg`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `one_lt_two`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (44): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.le_one`, `ContDiffBump.nonneg'`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_eq`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasCompactSupport.deriv`, `HasDerivAt.comp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `deriv_const`, `deriv_mul`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_mul`, `norm_nonneg`, `tsupport_deriv_subset`
- Mathlib.Basic (5): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`
- Mathlib.MeasureTheory (70): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (38): `Eq.trans_lt`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.add`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_eq`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_irrefl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (28): `Continuous.comp`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `closure_minimal`, `continuous_const`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `subset_tsupport`, `tsupport_mul_subset_left`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 427 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
