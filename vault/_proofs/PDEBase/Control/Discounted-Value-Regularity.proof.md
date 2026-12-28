---
note: "Discounted-Value-Regularity"
lean_digest: "sha256:157513b1a76892843a4f7b3a309468cc4d2f1799167086cb61f7b5f5bba81973"
---

<!-- generated:start -->
# Proof of Bounds and Hölder regularity of the discounted value function

The record of the Lean proof of [[Discounted-Value-Regularity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.abs_discountedValue_le_of_compact`, in `PDEBase.Control.DiscountedValue`
- `PDEBase.Control.discountedValue_lipschitz_of_gt_of_compact`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_holder_of_eq_of_compact`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_holder_of_lt_of_compact`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_uniformContinuous_of_compact`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.abs_discountedValue_le`, in `PDEBase.Control.DiscountedValue`
- `PDEBase.Control.discountedValue_lipschitz_of_gt`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_holder_of_eq`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_holder_of_lt`, in `PDEBase.Control.DiscountedValueRegularity`
- `PDEBase.Control.discountedValue_uniformContinuous`, in `PDEBase.Control.DiscountedValueRegularity`

## Prerequisites

### Used in the statement

- [[Controlled-Trajectory]]
- [[Mathlib-Integral]]
- [[Discounted-Value-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

- [[Controlled-ODE-Existence-Uniqueness]]
- [[Discounted-Value-DPP]]
- [[Gronwall-Integral-Form]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (59): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add_right`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `div_le_one`, `div_le_self`, `div_neg`, `div_nonneg`, `div_one`, `div_pos`, `inv_neg`, `le_add_of_nonneg_right`, `le_div_iff₀`, `mul_comm`, `mul_div_cancel_right₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_div`, `neg_eq_zero`, `neg_lt_zero`, `neg_mul`, `neg_mul_neg`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_div_mul_eq_div`, `one_div_nonneg`, `one_div_pos`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_div`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_pos`, `zero_add`, `zero_le_one`, `zero_le_two`
- Mathlib.Analysis (40): `ContinuousOn.norm`, `ENNReal.ofReal_rpow_of_nonneg`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`, `Real.continuous_exp`, `Real.div_rpow`, `Real.exp_add`, `Real.exp_le_one_iff`, `Real.exp_log`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_exp`, `Real.log_inv`, `Real.log_le_sub_one_of_pos`, `Real.log_pos`, `Real.log_rpow`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.one_le_rpow`, `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_def_of_pos`, `Real.rpow_le_one`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `Real.zero_rpow`, `dist_eq_norm`, `enorm_ne_top`, `hasDerivAt_id`, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`, `norm_add_le`, `norm_eq_zero`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (5): `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `NNReal.coe_nonneg`, `NNReal.coe_pos`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (39): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.integrableOn_empty`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_mono_on`, `Real.volume_Ioc`, `integrableOn_Ici_iff_integrableOn_Ioi`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ici`, `measurableSet_Ioc`, `measurable_const`
- Mathlib.Order (25): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Icc_subset_Ici_self`, `Set.Ioc_eq_empty`, `Set.mem_Ici`, `Set.uIcc_subset_Icc`, `Set.uIoc_of_le`, `csInf_le`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`, `lt_trichotomy`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.mul`, `ContinuousOn.mono`, `ContinuousOn.sub`, `HolderWith.uniformContinuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `dist_nonneg`, `edist_dist`

The proof also uses 420 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
