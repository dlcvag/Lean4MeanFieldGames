---
note: "Interval-Dirichlet-Classical-Regularity"
lean_digest: "sha256:5f65c37e64a5b69d30adb21efab4eb3106b4e4fc98d389d636a50ecbb0c15958"
---

<!-- generated:start -->
# Proof of Classical C² regularity for the Dirichlet problem on an interval (continuous right-hand side)

The record of the Lean proof of [[Interval-Dirichlet-Classical-Regularity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_dirichlet_classical_regularity`, in `PDEBase.Elliptic.IntervalDirichlet`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Interval-Dirichlet-Weak-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Function.support_mul_subset_right`, `abs_lt`, `abs_neg`, `abs_sub_pos`, `add_comm`, `add_zero`, `div_pos`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_mul`, `one_le_two`, `one_mul`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (33): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.hasDerivAt_iff`, `HasDerivAt.add`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `contDiff_succ_iff_deriv`, `deriv_sub_const`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.MeasureTheory (55): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.congr`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (33): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_right`, `min_le_left`, `min_le_right`
- Mathlib.Topology (32): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.neg`, `ContinuousOn.add`, `ContinuousOn.comp_continuous`, `ContinuousOn.sub`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Icc_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `LipschitzWith.const`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.continuousWithinAt_iff`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `closure_minimal`, `continuousOn_const`, `continuous_const`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 344 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
