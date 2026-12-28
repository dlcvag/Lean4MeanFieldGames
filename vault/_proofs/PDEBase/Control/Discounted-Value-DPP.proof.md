---
note: "Discounted-Value-DPP"
lean_digest: "sha256:7cf8c956be1673dd881f686bb1c690118f39775f876afb6cb8d5077a40c6d883"
---

<!-- generated:start -->
# Proof of Dynamic programming principle for the discounted value function

The record of the Lean proof of [[Discounted-Value-DPP]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.discountedValue_dpp_of_compact`, in `PDEBase.Control.DiscountedValue`
- `PDEBase.Control.discountedValue_dpp`, in `PDEBase.Control.DiscountedValue`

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
- [[Discounted-Value-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `add_assoc`, `add_sub_cancel_right`, `add_zero`, `div_eq_mul_inv`, `div_one`, `div_pos`, `inv_neg`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_pos`, `zero_add`
- Mathlib.Analysis (10): `Real.continuous_exp`, `Real.exp_add`, `Real.exp_le_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `enorm_ne_top`, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`, `norm_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (48): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.congr`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.ite`, `Measurable.sub`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.integrableOn_empty`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_union`, `Real.volume_Ioc`, `integrableOn_Ici_iff_integrableOn_Ioi`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ici`, `measurableSet_Iic`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurable_const`, `measurable_id`
- Mathlib.Order (33): `Filter.Eventually.of_forall`, `Filter.eventually_of_mem`, `LE.le.trans`, `LT.lt.le`, `Set.Ioc_disjoint_Ioi_same`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Ioi_self`, `Set.Ioc_union_Ioi_eq_Ioi`, `Set.Ioi_subset_Ici_self`, `Set.Ioi_subset_Ioi`, `Set.mem_Ici`, `Set.mem_Iio`, `Set.mem_Ioi`, `Set.uIoc_of_le`, `csInf_le`, `exists_lt_of_csInf_lt`, `le_antisymm`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (22): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `ContinuousAt.comp`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.sub`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousWithinAt.congr_of_eventuallyEq`, `ContinuousWithinAt.eq_1`, `IsOpen.mem_nhds`, `Metric.tendsto_nhdsWithin_nhds`, `Real.dist_eq`, `continuousAt_const`, `continuousAt_id`, `continuous_const`, `continuous_id`, `isOpen_Iio`, `isOpen_Ioi`, `nhdsWithin_le_nhds`

The proof also uses 408 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
