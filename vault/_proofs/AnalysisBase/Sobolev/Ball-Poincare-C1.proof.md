---
note: "Ball-Poincare-C1"
lean_digest: "sha256:673ab679293445b76ff7c04c832a3238ea6f2d973ec935c699abc06152d6ddd6"
---

<!-- generated:start -->
# Proof of Poincaré's inequality on balls for $C^1$ functions

The record of the Lean proof of [[Ball-Poincare-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.ball_poincare_c1`, in `AnalysisBase.Sobolev.MorreyC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Ball-Potential-Estimate-C1]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `CharP.cast_eq_zero`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_lt_add`, `add_sub_cancel_left`, `div_eq_mul_inv`, `div_mul_cancel₀`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pos_of_pos`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_ne_zero`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_sub`, `neg_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div_mul_cancel`, `one_mul`, `one_ne_zero`, `one_pos`, `pos_iff_ne_zero`, `pow_pos`, `smul_eq_mul`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (49): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousOn.enorm`, `ContinuousOn.norm`, `ContinuousOn.rpow_const`, `ContinuousWithinAt.enorm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `ENNReal.inv_rpow`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.one_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.rpow_pos`, `ENNReal.rpow_sub`, `ENNReal.rpow_zero`, `ENNReal.zero_rpow_of_pos`, `MeasureTheory.integrableOn_ball_of_norm_le_rpow`, `Real.enorm_eq_ofReal`, `Real.enorm_eq_ofReal_abs`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_add`, `Real.rpow_add_one`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `convex_ball`, `dist_eq_norm`, `enorm_ne_top`, `enorm_smul`, `enorm_zero`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `integral_rpow`, `measurable_fderiv`, `mem_ball_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `ofReal_norm`, `preimage_add_ball`
- Mathlib.Basic (19): `ENNReal.inv_mul_cancel`, `ENNReal.inv_ne_top`, `ENNReal.mul_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `Real.HolderConjugate.symm`, `Real.HolderTriple.pos`, `Real.holderConjugate_iff`, `eq_or_ne`
- Mathlib.Data (9): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_sub`, `Nat.cast_zero`, `Set.ext`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.univ_inter`
- Mathlib.LinearAlgebra (1): `Module.nontrivial_of_finrank_pos`
- Mathlib.MeasureTheory (86): `AEMeasurable.pow_const`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_compact`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.mul`, `Measurable.norm`, `Measurable.pow`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.Measure.addHaar_ball`, `MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.MeasurePreserving.integrableOn_comp_preimage`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage`, `MeasureTheory.ae_eq_of_subset_of_measure_ge`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_zero`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_fun_norm_addHaar`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.measure_mono_null`, `MeasureTheory.norm_setIntegral_le_of_norm_le_const`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setAverage_const`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setAverage_fun_sub`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_indicator`, `MeasureTheory.setLIntegral_mono'`, `Metric.measure_ball_pos`, `aemeasurable_const`, `intervalIntegral.integral_of_le`, `measurableEmbedding_addLeft`, `measurableSet_Iio`, `measurableSet_Ioi`, `measurableSet_ball`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_norm`, `measurable_snd`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ioi_inter_Iio`, `Set.mem_Iio`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_le`
- Mathlib.Topology (20): `ContinuousAt.continuousWithinAt`, `ContinuousOn.abs`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousOn.sub`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `IsOpen.interior_eq`, `Metric.ball_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_closedBall`, `continuousOn_const`, `continuousWithinAt_const`, `dist_comm`, `dist_triangle`, `interior_subset`, `isOpen_Ioi`, `isOpen_interior`, `subset_closure`

The proof also uses 447 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
