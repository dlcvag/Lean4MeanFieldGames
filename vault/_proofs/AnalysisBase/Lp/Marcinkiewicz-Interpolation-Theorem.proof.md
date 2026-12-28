---
note: "Marcinkiewicz-Interpolation-Theorem"
lean_digest: "sha256:d526eee056c3cd200890502272356f8eb07641d30a61cc4a3bd1b69e9870897e"
---

<!-- generated:start -->
# Proof of Marcinkiewicz Interpolation Theorem

The record of the Lean proof of [[Marcinkiewicz-Interpolation-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.marcinkiewicz_interpolation_theorem`, in `AnalysisBase.Lp.MarcinkiewiczFull`
- `AnalysisBase.Lp.marcinkiewicz_interpolation_bound`, in `AnalysisBase.Lp.MarcinkiewiczFull`
- `AnalysisBase.Lp.marcinkiewicz_interpolation_bound_top`, in `AnalysisBase.Lp.MarcinkiewiczFullEndpoint`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

- [[Lp-Norm-Distribution-Function]]
- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (104): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Set.indicator_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_div`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos`, `abs_sub_comm`, `add_comm`, `add_le_add`, `add_mul`, `add_nonneg`, `add_pos`, `add_pos'`, `add_zero`, `div_div`, `div_eq_div_iff`, `div_eq_iff`, `div_eq_mul_inv`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one`, `div_mul_cancel₀`, `div_ne_zero`, `div_neg_iff`, `div_neg_of_pos_of_neg`, `div_nonneg`, `div_one`, `div_pos`, `div_pos_iff_of_pos_right`, `div_self`, `eq_div_iff`, `inv_injective`, `inv_inv`, `inv_le_inv₀`, `inv_lt_inv₀`, `inv_mul_cancel₀`, `inv_mul_eq_div`, `inv_nonneg`, `inv_pos`, `inv_pos_of_pos`, `le_add_left`, `le_add_of_nonneg_right`, `le_add_right`, `le_div_iff₀`, `lt_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_cancel_left₀`, `mul_div_cancel₀`, `mul_eq_zero`, `mul_inv_rev`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_ne_zero`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_iff_of_pos_left`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_sub`, `one_div`, `one_div_mul_cancel`, `one_div_nonneg`, `one_div_pos`, `one_le_div`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_mul`, `sub_ne_zero`, `sub_ne_zero_of_ne`, `sub_neg`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_le_two`, `zero_lt_one`
- Mathlib.Analysis (50): `ENNReal.div_rpow_of_nonneg`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.one_rpow`, `ENNReal.rpow_add`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_le_rpow_iff`, `ENNReal.rpow_mul`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_neg`, `ENNReal.rpow_one`, `ENNReal.rpow_pos`, `ENNReal.rpow_sub`, `ENNReal.zero_rpow_of_pos`, `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, `Real.div_rpow`, `Real.enorm_eq_ofReal_abs`, `Real.inv_rpow`, `Real.lt_rpow_inv_iff_of_neg`, `Real.lt_rpow_inv_iff_of_pos`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_inv_lt_iff_of_neg`, `Real.rpow_inv_lt_iff_of_pos`, `Real.rpow_le_one`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_ge`, `Real.rpow_le_rpow_of_nonpos`, `Real.rpow_le_self_of_one_le`, `Real.rpow_mul`, `Real.rpow_neg`, `Real.rpow_neg_eq_inv_rpow`, `Real.rpow_neg_one`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `enorm_zero`, `integrableOn_Ioi_rpow_of_lt`, `integral_Ioi_rpow_of_lt`, `integral_rpow`, `intervalIntegral.intervalIntegrable_rpow'`, `norm_eq_zero`, `norm_nonneg`, `norm_smul`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (41): `ENNReal.coe_lt_top`, `ENNReal.coe_ne_top`, `ENNReal.coe_nnreal_eq`, `ENNReal.div_eq_inv_mul`, `ENNReal.inv_eq_top`, `ENNReal.inv_le_one`, `ENNReal.inv_mul_cancel`, `ENNReal.inv_ne_top`, `ENNReal.inv_ne_zero`, `ENNReal.inv_pos`, `ENNReal.inv_top`, `ENNReal.le_div_iff_mul_le`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.mul_pos_iff`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_add`, `ENNReal.toReal_inv`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.toReal_pos_iff`, `ENNReal.zero_div`, `ENNReal.zero_lt_top`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_nonneg`
- Mathlib.Data (8): `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_left`, `Set.ext`, `Set.inter_eq_left`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_ofPred_eq`
- Mathlib.MeasureTheory (78): `AEMeasurable.congr`, `AEMeasurable.div`, `AEMeasurable.mul`, `AEMeasurable.pow_const`, `Antitone.measurable`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.ennreal_ofReal`, `Measurable.ite`, `Measurable.max`, `Measurable.mul`, `Measurable.pow_const`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.div₀`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.nullMeasurableSet_le`, `MeasureTheory.AEStronglyMeasurable.piecewise`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_le_const_iff_forall_gt_measure_zero`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_congr_norm_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_zero`, `MeasureTheory.lintegral_add_right'`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_map_equiv`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.lintegral_union`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_ae`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_le`, `MeasureTheory.memLp_iff`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_congr_fun`, `Monotone.measurable`, `Real.smul_map_volume_mul_left`, `aemeasurable_const`, `essSup_le_of_ae_le`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Iio`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (55): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.isCobounded_le_of_bot`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.not_ge`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Ioc_union_Ioi_eq_Ioi`, `Set.Ioi_subset_Ioi`, `Set.mem_Iio`, `Set.mem_Ioi`, `Set.mem_Ioo`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_min`, `le_of_eq`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_max_iff`, `lt_max_of_lt_left`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `lt_top_iff_ne_top`, `lt_trichotomy`, `max_comm`, `max_eq_left`, `max_eq_right`, `max_le`, `max_le_iff`, `max_le_max_right`, `min_eq_left`, `min_eq_right`, `min_le_min_left`, `min_le_right`, `ne_of_gt`, `not_lt`, `not_lt_of_ge`, `top_unique`
- Mathlib.Topology (4): `Iio_mem_nhds`, `Ioi_mem_nhds`, `mem_nhdsWithin_of_mem_nhds`, `self_mem_nhdsWithin`

The proof also uses 540 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
