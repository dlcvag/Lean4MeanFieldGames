---
note: "Riemann-Problem-Rarefaction-Solution"
lean_digest: "sha256:c6525b7f2568ed22bef8eb7a87f38174eb5e82214019d8a5490f2b3366a16656"
---

<!-- generated:start -->
# Proof of Rarefaction wave solution of Riemann's problem

The record of the Lean proof of [[Riemann-Problem-Rarefaction-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.riemann_problem_rarefaction`, in `PDEBase.Hyperbolic.RiemannProblem`

## Prerequisites

### Used in the statement

- [[Flux-Derivative-Inverse]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Riemann-Problem-Initial-Data]]
- [[Riemann-Problem-Rarefaction-Wave]]
- [[Scalar-Conservation-Law-Entropy-Condition]]
- [[Scalar-Conservation-Law-Integral-Solution]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Flux-Derivative-Inverse-Spec]]
- [[Rankine-Hugoniot-Piecewise-Constant]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_lt`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_zero`, `add_pos'`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_iff₀`, `div_one`, `div_pos`, `half_pos`, `le_abs_self`, `lt_div_iff₀`, `map_add`, `mul_div_cancel_left₀`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_pos`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (39): `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.iterate_deriv'`, `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_fderivWithin`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.congr_of_eventuallyEq`, `HasStrictDerivAt.hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `enorm_ne_top`, `fderivWithin_of_mem_nhds`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `intervalIntegral.mul_integral_comp_mul_left`, `monotone_of_deriv_nonneg`, `norm_indicator_le_norm_self`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_eq_self_of_subset_right`, `Set.mapsTo_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (49): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.integral_hasStrictDerivAt`, `Continuous.intervalIntegrable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable_of_Icc`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.ite`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.norm`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.integrable_indicator`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_indicator`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_singleton`, `intervalIntegrable_const`, `intervalIntegral.continuous_primitive`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Iio`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurable_const`
- Mathlib.Order (44): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.not_ge`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `StrictMono.monotone`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_le_max_left`, `max_self`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_min_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (48): `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousWithinAt.tendsto`, `Filter.Tendsto.min`, `Filter.Tendsto.mul`, `Filter.Tendsto.neg`, `Filter.Tendsto.prodMk_nhds`, `HasCompactSupport.intro`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `Ioo_mem_nhds`, `IsCompact.isBounded`, `IsCompact.prod`, `IsOpen.inter`, `IsOpen.mem_nhds`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_fst`, `continuousOn_id`, `continuousOn_snd`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_closure`, `isOpen_lt`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_nhds_unique`

The proof also uses 453 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
