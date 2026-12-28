---
note: "Morrey-Inequality-C1"
lean_digest: "sha256:6ceb8ad3aed8d3aee0e8006c7ce0ea6440f95cdde192da06d2b67157b6fe31f1"
---

<!-- generated:start -->
# Proof of Morrey's inequality for $C^1$ functions

The record of the Lean proof of [[Morrey-Inequality-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.morrey_inequality_c1`, in `AnalysisBase.Sobolev.MorreyC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[Ball-Potential-Estimate-C1]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `CharP.cast_eq_zero`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `add_comm`, `add_le_add`, `add_pos`, `add_pos'`, `add_sub_cancel_left`, `div_one`, `div_pos`, `div_pow`, `inv_pos_of_pos`, `le_self_add`, `lt_div_iff₀`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul'`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `pow_pos`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (41): `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `Continuous.enorm`, `ContinuousOn.norm`, `ContinuousOn.rpow_const`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `MeasureTheory.integrableOn_ball_of_norm_le_rpow`, `Real.enorm_eq_ofReal_abs`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `dist_eq_norm`, `enorm_sub_le`, `enorm_zero`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `integral_rpow`, `measurable_fderiv`, `mem_ball_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `ofReal_norm`, `preimage_add_ball`
- Mathlib.Basic (12): `ENNReal.mul_le_iff_le_inv`, `ENNReal.ofReal_add`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_natCast`, `ENNReal.toReal_one`, `ENNReal.toReal_pos`, `Real.holderConjugate_iff`
- Mathlib.Data (13): `Fintype.card_fin`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_sub`, `Nat.cast_zero`, `Nat.one_le_cast`, `Set.ext`, `Set.univ_inter`, `eq_intCast`, `eq_natCast`
- Mathlib.LinearAlgebra (1): `Module.nontrivial_of_finrank_pos`
- Mathlib.MeasureTheory (57): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousOn.integrableOn_compact`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.norm`, `Measurable.pow`, `Measurable.pow_const`, `Measurable.sub_const`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.Measure.addHaar_ball_of_pos`, `MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MeasurePreserving.integrableOn_comp_preimage`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage`, `MeasureTheory.ae_eq_of_subset_of_measure_ge`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_fun_norm_addHaar`, `MeasureTheory.integral_indicator`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_indicator`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_le_lintegral`, `Metric.measure_ball_pos`, `intervalIntegral.integral_of_le`, `measurableEmbedding_addLeft`, `measurableSet_Iio`, `measurableSet_Ioi`, `measurableSet_ball`, `measurable_const`, `measurable_id`, `measurable_norm`
- Mathlib.Order (20): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioi_inter_Iio`, `Set.mem_Iio`, `iSup_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`
- Mathlib.Topology (12): `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.abs`, `ContinuousOn.sub`, `Metric.ball_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `continuousOn_const`, `continuous_const`, `dist_comm`, `dist_triangle`

The proof also uses 488 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
