---
note: "Interval-Sturm-Liouville-Dirichlet-Classical-Regularity"
lean_digest: "sha256:65048bfa18d55ac660724fe3e29e35789a19d975d3b56130af10f484419f4bb8"
---

<!-- generated:start -->
# Proof of Classical regularity for the Sturm–Liouville Dirichlet problem on an interval

The record of the Lean proof of [[Interval-Sturm-Liouville-Dirichlet-Classical-Regularity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_classical_regularity`, in `PDEBase.Elliptic.IntervalSturmLiouville`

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

- [[Interval-Sobolev-Product-Rule]]
- [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Function.support_mul_subset_right`, `abs_le`, `abs_lt`, `div_pos`, `mul_div_cancel_left₀`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_le_two`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (35): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.div`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_normed_eq`, `ContDiffBump.zero_of_le_dist`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul`, `HasDerivAt.unique`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiffOn_const`, `contDiff_const`, `contDiff_one_iff_deriv`, `contDiff_succ_iff_deriv`, `enorm_ne_top`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.MeasureTheory (57): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.neg`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (42): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `inf_of_le_right`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_total`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_le`, `max_self`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `sup_of_le_right`
- Mathlib.Topology (35): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `Filter.Eventually.self_of_nhds`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Ioo_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.exists_thickening_subset_open`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall`, `Metric.mem_thickening_iff`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_const`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `isOpen_lt`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 371 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
