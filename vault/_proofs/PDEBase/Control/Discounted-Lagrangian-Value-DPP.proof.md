---
note: "Discounted-Lagrangian-Value-DPP"
lean_digest: "sha256:278f8fd5947e2053a6fc615943825c951353a6cba401b32cb03b06d7319501c3"
---

<!-- generated:start -->
# Proof of Dynamic programming principle for the discounted Lagrangian value function

The record of the Lean proof of [[Discounted-Lagrangian-Value-DPP]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.discountedLagrangianAction_split`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianValue_le_segment`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianValue_dpp`, in `PDEBase.Control.DiscountedLagrangianValue`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Discounted-Lagrangian-Value]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Discounted-Lagrangian-Value-Bounds]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_assoc`, `add_sub_cancel_right`, `div_one`, `div_pos`, `lt_add_of_pos_right`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_add_cancel`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `zero_add`
- Mathlib.Analysis (12): `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`, `HasDerivAt.neg`, `Real.continuous_exp`, `Real.exp_add`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_exp`, `enorm_ne_top`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (32): `Continuous.intervalIntegrable`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.congr`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `MeasureTheory.Integrable.comp_add_right`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.union`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_union`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measurableSet_Ioi`
- Mathlib.Order (25): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.Ioc_disjoint_Ioi_same`, `Set.Ioc_subset_Ioi_self`, `Set.Ioc_union_Ioi_eq_Ioi`, `Set.Ioi_subset_Ioi`, `Set.mem_Ioi`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `exists_lt_of_csInf_lt`, `le_antisymm`, `le_csInf`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `lt_of_not_ge`, `max_eq_left`, `ne_of_gt`, `not_le`
- Mathlib.Topology (5): `Continuous.comp`, `Continuous.mul`, `Continuous.neg`, `continuous_const`, `continuous_id`

The proof also uses 377 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
