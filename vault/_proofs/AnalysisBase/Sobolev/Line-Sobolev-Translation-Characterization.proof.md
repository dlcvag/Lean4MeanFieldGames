---
note: "Line-Sobolev-Translation-Characterization"
lean_digest: "sha256:3906264e38994d9f1e6ebf045dfff2170a6c45af06c2545d750a64b277ef0acf"
---

<!-- generated:start -->
# Proof of Translation Characterization of $W^{1,p}(\mathbb{R})$

The record of the Lean proof of [[Line-Sobolev-Translation-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.line_sobolev_translation_characterization`, in `AnalysisBase.Sobolev.IntervalCharacterizations`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]
- [[Linfty-Weak-Star-Compactness]]
- [[Sobolev-One-Variable-Absolutely-Continuous]]
- [[Young-Convolution-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (59): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.mem_add`, `abs_div`, `abs_inv`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_pos`, `add_le_add`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_eq_inv_mul`, `div_le_iff₀`, `div_lt_one`, `div_one`, `div_pos`, `half_lt_self`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_one`, `inv_pos`, `inv_pos_of_pos`, `map_add`, `map_sub`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `neg_eq_zero`, `neg_ne_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_div_mul_cancel`, `one_div_nonneg`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (64): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.smul`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `Continuous.norm`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `DifferentiableAt.hasDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.one_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.deriv`, `HasCompactSupport.hasDerivAt_convolution_left`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.neg`, `LinearMap.mkContinuous_norm_le`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le`, `MeasureTheory.convolution_lsmul_swap`, `MeasureTheory.support_convolution_subset`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_id`, `convex_univ`, `cthickening_cthickening`, `deriv_add`, `deriv_const_mul`, `dist_eq_norm`, `exists_extension_norm_eq`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope_zero`, `norm_div`, `norm_le_zero_iff`, `norm_mul`, `norm_nonneg`, `norm_zero`, `ofReal_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (17): `ENNReal.HolderConjugate.conjExponent`, `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `Real.HolderConjugate.conjExponent`, `eq_or_ne`
- Mathlib.Data (7): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (89): `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.symm`, `Continuous.aestronglyMeasurable`, `Continuous.integrableOn_Icc`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.memLp_of_hasCompactSupport`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `IsCompact.measurableSet`, `IsCompact.measure_lt_top`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul_const`, `Measurable.pow_const`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.div₀`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.ae_le_lpNorm_exponent_top`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNormEssSup_le_of_ae_bound`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.eLpNorm_sub_le_of_dist_bdd`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_Ioc`, `aemeasurable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `intervalIntegral.norm_integral_le_of_norm_le_const_ae`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (33): `Eq.le`, `Eq.trans_le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_eq`, `LT.lt.trans_le`, `Set.Ioc_subset_Icc_self`, `StrictMono.tendsto_atTop`, `eq_or_lt_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (48): `Continuous.add`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.sub`, `Continuous.tendsto`, `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.mul`, `Filter.Tendsto.neg`, `HasCompactSupport.add`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.isCompact`, `HasCompactSupport.smul_left`, `HasCompactSupport.zero`, `IsCompact.cthickening`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.ball_subset_closedBall`, `Metric.cthickening_closure`, `Metric.cthickening_mono`, `Metric.isClosed_cthickening`, `Metric.mem_cthickening_of_dist_le`, `Metric.self_subset_cthickening`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `closure_minimal`, `continuous_abs`, `continuous_const`, `continuous_id`, `continuous_id'`, `dist_self`, `ge_of_tendsto`, `image_eq_zero_of_notMem_tsupport`, `le_of_tendsto`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_order`, `tsupport_add`, `tsupport_smul_subset_right`, `tsupport_zero`

The proof also uses 538 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
