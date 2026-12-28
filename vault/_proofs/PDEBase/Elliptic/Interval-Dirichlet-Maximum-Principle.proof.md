---
note: "Interval-Dirichlet-Maximum-Principle"
lean_digest: "sha256:33945c900269bcc7c1bcacc10378e5ed8544c2426acff5c1c8db95c25158ef7e"
---

<!-- generated:start -->
# Proof of Maximum principle for the Dirichlet problem on an interval

The record of the Lean proof of [[Interval-Dirichlet-Maximum-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_dirichlet_maximum_principle`, in `PDEBase.Elliptic.IntervalDirichlet`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Function.support_mul_subset_right`, `abs_lt`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_pos`, `div_pos`, `max_neg_neg`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_inj`, `neg_mul`, `one_le_two`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (28): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.hasDerivAt_iff`, `HasDerivAt.comp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.sub_const`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.norm_eq_abs`, `coe_nnnorm`, `contDiff_const`, `contDiff_one_iff_deriv`, `enorm_ne_top`, `hasDerivAt_id`, `lipschitzWith_of_nnnorm_deriv_le`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (3): `ENNReal.ofReal_one`, `NNReal.coe_le_coe`, `NNReal.coe_one`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.MeasureTheory (62): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.ae_differentiableAt`, `AbsolutelyContinuousOnInterval.congr`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzWith.comp_absolutelyContinuousOnInterval`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.neg`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_nonpos_of_ae`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (37): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_min`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_left`, `min_le_left`, `min_le_right`
- Mathlib.Topology (33): `Continuous.comp_continuousOn`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.sub`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Icc_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.continuousWithinAt_iff`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `closure_minimal`, `continuousOn_const`, `continuous_const`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 351 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
