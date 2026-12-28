---
note: "Cauchy-Value-Zero-Data-Lipschitz"
lean_digest: "sha256:19c528399f1d1233faa26f30bd149d005faf4b58c44774ecca8a7809c5bc68a1"
---

<!-- generated:start -->
# Proof of Lipschitz regularity of the Cauchy value function with zero initial data

The record of the Lean proof of [[Cauchy-Value-Zero-Data-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.cauchyValue_zeroData_lipschitz`, in `PDEBase.Control.CauchyValueZeroDataLipschitz`
- `PDEBase.Control.cauchyValue_zeroData_continuousOn_isBounded`, in `PDEBase.Control.CauchyValueZeroDataLipschitz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Value-DPP]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_le`, `add_assoc`, `add_le_add`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_pos`, `inv_mul_cancel₀`, `mul_comm`, `mul_div_cancel₀`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_mul`, `neg_neg_of_pos`, `neg_one_smul`, `neg_sub`, `neg_zero`, `smul_smul`, `sub_eq_zero`, `sub_le_self`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`
- Mathlib.Analysis (11): `Real.norm_eq_abs`, `dist_eq_norm`, `enorm_ne_top`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_inv`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (14): `Continuous.intervalIntegrable`, `IntervalIntegrable.comp_add_right_iff`, `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `eq_or_lt_of_le`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_total`, `lt_of_le_of_lt`, `ne_of_gt`, `not_le`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.comp`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Metric.continuousOn_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `dist_nonneg`

The proof also uses 304 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
