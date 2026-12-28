---
note: "Interval-W2-Infinity-Lipschitz-Derivative"
lean_digest: "sha256:195630a8f82ad519020be398c2aac50aa94bff61a222183114fa56de02b1e5b8"
---

<!-- generated:start -->
# Proof of The derivative of a $C^1$ function in $W^{2,\infty}(a,b)$ is Lipschitz

The record of the Lean proof of [[Interval-W2-Infinity-Lipschitz-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.lipschitzOnWith_derivWithin_of_weak_second_deriv`, in `AnalysisBase.Sobolev.IntervalLipschitzDeriv`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Interval-Sobolev-Space]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Function.support_mul_subset_right`, `abs_of_nonneg`, `abs_sub_comm`, `div_pos`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos_of_lt`, `sub_self`, `zero_add`, `zero_sub`
- Mathlib.Analysis (32): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.differentiableOn`, `DifferentiableAt.hasDerivAt`, `DifferentiableOn.differentiableAt`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.norm_eq_abs`, `contDiffOn_const`, `contDiff_const`, `contDiff_one_iff_deriv`, `derivWithin_of_mem_nhds`, `enorm_ne_top`, `norm_mul`, `norm_nonneg`, `toReal_enorm`, `uniqueDiffOn_Icc`
- Mathlib.Basic (1): `ENNReal.toReal_mono`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_singleton`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`
- Mathlib.MeasureTheory (58): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `Set.Countable.ae_notMem`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_of_norm_le`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (33): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.refl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.false`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_eq_right`, `min_eq_left`, `min_le_left`, `min_le_right`
- Mathlib.Topology (25): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousOn.mono`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Icc_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Real.dist_eq`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `lipschitzOnWith_iff_dist_le_mul`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 328 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
