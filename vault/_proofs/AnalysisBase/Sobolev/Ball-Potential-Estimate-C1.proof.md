---
note: "Ball-Potential-Estimate-C1"
lean_digest: "sha256:a352bd5d5b5695fb4f50bedd6e36d7257542d9ba6265d53e212b1f613282b6d5"
---

<!-- generated:start -->
# Proof of Ball potential estimate for $C^1$ functions

The record of the Lean proof of [[Ball-Potential-Estimate-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.ball_potential_estimate_c1`, in `AnalysisBase.Sobolev.BallPotentialEstimate`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `CharP.cast_eq_zero`, `Set.indicator_indicator`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_le_add`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_eq_mul_inv`, `div_le_div_iff_of_pos_right`, `div_lt_iff₀`, `div_neg`, `div_one`, `div_pos`, `inv_pos_of_pos`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_add_cancel`, `neg_add_rev`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_div_mul_cancel`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_pos`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (52): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `Continuous.enorm`, `ContinuousLinearMap.le_opENorm`, `ContinuousLinearMap.opNorm_subsingleton`, `ContinuousOn.clm_apply`, `ContinuousOn.norm`, `ContinuousOn.rpow_const`, `Convex.add_smul_sub_mem`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.one_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `MeasureTheory.integrableOn_ball_of_norm_le_rpow`, `Real.div_rpow`, `Real.enorm_eq_ofReal`, `Real.enorm_eq_ofReal_abs`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_natCast`, `Real.rpow_neg`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.zero_rpow`, `convex_closedBall`, `dist_eq_norm`, `enorm_smul`, `enorm_zero`, `finrank_euclideanSpace_fin`, `hasDerivAt_id`, `integral_rpow`, `measurable_fderiv`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `ofReal_norm`, `preimage_add_ball`
- Mathlib.Basic (5): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `Real.holderConjugate_iff`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.preimage_image_eq`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (75): `Continuous.measurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.const_add`, `Measurable.const_mul`, `Measurable.const_smul`, `Measurable.dist`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.fst`, `Measurable.fun_const_smul`, `Measurable.fun_smul`, `Measurable.indicator`, `Measurable.mul`, `Measurable.norm`, `Measurable.pow`, `Measurable.pow_const`, `Measurable.smul_const`, `Measurable.snd`, `Measurable.sub_const`, `MeasurableEmbedding.comp`, `MeasurableEmbedding.measurableSet_image`, `MeasurableSet.inter`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.Measure.map_addHaar_smul`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.map_smul`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrableOn_comp_preimage`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_zero`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.map_add_left_eq_self`, `MeasureTheory.map_add_right_eq_self`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_map`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.setLIntegral_smul_measure`, `Real.volume_Ioc`, `aemeasurable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableEmbedding_addLeft`, `measurableEmbedding_addRight`, `measurableEmbedding_const_smul₀`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurableSet_ball`, `measurableSet_closedBall`, `measurableSet_lt`, `measurable_const`, `measurable_id`, `measurable_id'`, `measurable_norm`, `measurable_snd`
- Mathlib.Order (23): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_eq_empty`, `Set.Ioc_inter_Ioi`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioi`, `Set.mem_uIcc`, `Set.uIcc_of_le`, `eq_or_lt_of_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `ne_of_gt`
- Mathlib.Topology (19): `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.abs`, `ContinuousOn.comp`, `ContinuousOn.sub`, `Metric.mem_ball`, `Metric.mem_closedBall`, `continuousOn_const`, `continuousOn_id`, `continuous_const`, `continuous_id`, `continuous_id'`, `dist_comm`, `dist_triangle`

The proof also uses 456 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
