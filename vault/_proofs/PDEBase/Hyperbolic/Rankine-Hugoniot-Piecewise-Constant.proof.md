---
note: "Rankine-Hugoniot-Piecewise-Constant"
lean_digest: "sha256:02865953121f515ab0f6a69effb960f03825882a077df76b3016ad97f585dccb"
---

<!-- generated:start -->
# Proof of Rankine–Hugoniot condition for piecewise-constant waves

The record of the Lean proof of [[Rankine-Hugoniot-Piecewise-Constant]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.isIntegralSolution_piecewiseConst_iff`, in `PDEBase.Hyperbolic.RankineHugoniot`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Scalar-Conservation-Law-Integral-Solution]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_abs_le_abs_sub`, `abs_zero`, `add_le_add`, `add_lt_add_iff_right`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `le_abs_self`, `map_add`, `mul_eq_zero`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_abs_le`, `neg_mul`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_one`, `smul_eq_mul`, `smul_zero`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (41): `Asymptotics.IsLittleO.of_bound`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.pow`, `ContDiff.sub`, `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp_add_const`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.prodMk`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.congr_of_eventuallyEq`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_one_iff_deriv`, `contDiff_snd`, `enorm_ne_top`, `fderivWithin_of_mem_nhds`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_isLittleO_nhds_zero`, `hasDerivAt_pow`, `hasFDerivAt_const`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Basic (1): `ENNReal.mul_lt_top`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (63): `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.intervalIntegrable_of_Icc`, `IsClosed.measurableSet`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.ite`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.HasFiniteIntegral.restrict_of_bounded`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.intervalIntegrable`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.prod_apply_symm`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.lintegral_const`, `MeasureTheory.measure_univ_of_isAddLeftInvariant`, `MeasureTheory.memLp_congr_ae`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_real_Icc_of_le`, `Real.volume_singleton`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_Iio`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurable_const`, `measurable_fst`, `measure_Ioc_lt_top`
- Mathlib.Order (32): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.symm`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.not_ge`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Icc_subset_Ici_self`, `Set.Ioc_subset_Icc_self`, `Set.uIoc_of_le`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_max_of_lt_right`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_self`, `not_lt`, `sup_of_le_right`
- Mathlib.Topology (40): `Continuous.add`, `Continuous.comp`, `Continuous.congr`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `HasCompactSupport.intro`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.prod`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsOpen.inter`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `closure_minimal`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_Icc`, `isClosed_closure`, `isClosed_eq`, `isOpen_lt`, `subset_closure`

The proof also uses 417 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
