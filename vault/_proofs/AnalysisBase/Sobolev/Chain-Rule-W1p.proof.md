---
note: "Chain-Rule-W1p"
lean_digest: "sha256:c43f8da03fa16d1bfb53174e34cbcd77e0bb9bb359c138f7693d14a36e59acc6"
---

<!-- generated:start -->
# Proof of Chain rule in $W^{1,p}(\Omega)$

The record of the Lean proof of [[Chain-Rule-W1p]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.w1p_exists_comp_contDiff`, in `AnalysisBase.Sobolev.BrezisCrosswalk`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_nonneg`, `abs_sub`, `add_le_add_left`, `add_zero`, `div_le_one`, `div_lt_div_iff₀`, `div_lt_div_of_pos_right`, `div_one`, `div_pos`, `div_self`, `div_zero`, `exists_nat_one_div_lt`, `half_le_self`, `half_pos`, `left_ne_zero_of_mul`, `map_zero`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_one_div`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div_le_one_div_of_le`, `one_div_nonneg`, `one_lt_two`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_apply`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `zero_apply`, `zero_lt_one`
- Mathlib.Analysis (68): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearMap.precompR_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.lineDeriv_eq_fderiv`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.convolutionExists_right`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.const_sub`, `HasFDerivAt.fderiv`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.isometry`, `MeasureTheory.ConvolutionExistsAt.integrable`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.convolution_eq_swap`, `MeasureTheory.convolution_lsmul`, `Real.enorm_of_nonneg`, `Real.norm_eq_abs`, `TestFunction.contDiff`, `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`, `coe_nnnorm`, `contDiff_const`, `contDiff_id`, `continuous_enorm`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `enorm_zero`, `hasFDerivAt_id`, `innerSL_apply_apply`, `inner_self_eq_zero`, `inner_sub_left`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `lipschitzWith_of_nnnorm_deriv_le`, `mem_closedBall_zero_iff`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `ofReal_norm`, `support_fderiv_subset`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (18): `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `ENNReal.zero_lt_top`, `ENNReal.zero_ne_top`, `NNReal.coe_le_coe`, `Real.coe_toNNReal`, `eq_or_ne`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (102): `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.comp_memLp'`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.locallyIntegrableOn_comp`, `ContinuousOn.locallyIntegrableOn`, `ENNReal.measurable_ofReal`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `LipschitzWith.comp_memLp`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_smul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.IntegrableOn.of_forall_sdiff_eq_zero`, `MeasureTheory.LocallyIntegrableOn.aestronglyMeasurable`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_mono_set`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.locallyIntegrableOn_iff`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence'`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (26): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `StrictMono.tendsto_atTop`, `bot_le`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (63): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.tendsto`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousMap.continuous`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.mul_const`, `ENNReal.tendsto_nhds_zero`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_atTop`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `Filter.Tendsto.sub_const`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mul_left`, `IsCompact.cthickening`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.of_isClosed_subset`, `IsOpen.isLocallyClosed`, `Isometry.lipschitzWith`, `LipschitzWith.dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.closure_thickening_subset_cthickening`, `Metric.cthickening_mono`, `Metric.cthickening_subset_thickening'`, `Metric.isClosed_closedBall`, `Metric.isClosed_cthickening`, `Metric.isOpen_thickening`, `Metric.mem_closedBall`, `Metric.mem_cthickening_of_dist_le`, `Metric.mem_nhds_iff`, `Metric.mem_thickening_iff`, `Metric.self_subset_thickening`, `TopologicalSpace.Opens.isOpen`, `closure_minimal`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_comm`, `dist_self`, `dist_triangle`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isClosed_tsupport`, `squeeze_zero'`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `tsupport.eq_1`
- TauCeti.Analysis (8): `TauCeti.HasWeakFDerivOn.congr_ae`, `TauCeti.HasWeakFDerivOn.congr_ae_deriv`, `TauCeti.HasWeakFDerivOn.locallyIntegrableOn_deriv`, `TauCeti.W1p.gradient_mk`, `TauCeti.W1p.hasWeakFDerivOn`, `TauCeti.W1p.value_mk`, `TauCeti.hasWeakFDerivOn_iff`, `TauCeti.hasWeakLineDerivOn_iff_testFunction`

The proof also uses 528 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
