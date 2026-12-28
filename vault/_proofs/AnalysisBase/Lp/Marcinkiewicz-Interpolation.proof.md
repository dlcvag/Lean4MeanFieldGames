---
note: "Marcinkiewicz-Interpolation"
lean_digest: "sha256:d2611e87baa2d98ed5108dd6c3281be9b2ae6db02ab7df73863b4a6fa22d8ad9"
---

<!-- generated:start -->
# Proof of Diagonal Marcinkiewicz Interpolation Theorem

The record of the Lean proof of [[Marcinkiewicz-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.marcinkiewicz_interpolation`, in `AnalysisBase.Lp.Marcinkiewicz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_le_add`, `add_nonneg`, `add_zero`, `div_neg`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `inv_mul_cancel₀`, `inv_mul_eq_div`, `le_div_iff₀`, `lt_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_one_div`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_sub`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_add`, `zero_le_two`, `zero_lt_one`
- Mathlib.Analysis (24): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.top_rpow_of_pos`, `ENNReal.zero_rpow_of_pos`, `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, `Real.continuousAt_rpow_const`, `Real.div_rpow`, `Real.rpow_add`, `Real.rpow_add_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_neg`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `enorm_zero`, `integrableOn_Ioi_rpow_of_lt`, `integral_Ioi_rpow_of_lt`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (17): `ENNReal.div_eq_inv_mul`, `ENNReal.inv_eq_top`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_le_mul_iff_right`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofReal`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_inter_iff`, `Set.mem_ofPred_eq`, `Set.mem_singleton_iff`, `Set.univ_inter`
- Mathlib.MeasureTheory (63): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.congr`, `AEMeasurable.const_mul`, `AEMeasurable.div`, `AEMeasurable.indicator₀`, `AEMeasurable.mono_ac`, `AEMeasurable.mul`, `AEMeasurable.nullMeasurable`, `AEMeasurable.pow_const`, `AEMeasurable.prodMk`, `Antitone.measurable`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.indicator₀`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.nullMeasurableSet_le`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_indicator₀`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_mul_const'`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul_non_measurable₀`, `MeasureTheory.measure_mono_ae`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_mono_ae'`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply₀`, `Real.volume_Ioi`, `Real.volume_singleton`, `aemeasurable_const`, `measurableSet_Iic`, `measurableSet_Ioi`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_id'`, `measurable_snd`
- Mathlib.Order (27): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_Ioi`, `bot_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_iSup`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_irrefl`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (4): `Continuous.continuousAt`, `ContinuousAt.comp`, `ContinuousAt.continuousWithinAt`, `ENNReal.continuous_ofReal`

The proof also uses 363 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
