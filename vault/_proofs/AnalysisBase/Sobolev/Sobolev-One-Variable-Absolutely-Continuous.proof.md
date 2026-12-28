---
note: "Sobolev-One-Variable-Absolutely-Continuous"
lean_digest: "sha256:9d3487757984f4fe097adb75e1521ded2a3faf20bda56fdd00741d7c56ce2788"
---

<!-- generated:start -->
# Proof of One-dimensional Sobolev functions and absolute continuity

The record of the Lean proof of [[Sobolev-One-Variable-Absolutely-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`, in `AnalysisBase.Sobolev.SobolevLines`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_lt`, `add_zero`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_sub`
- Mathlib.Analysis (18): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `HasCompactSupport.deriv`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiff_const`, `contDiff_infty_iff_deriv`, `dist_zero_right`, `tsupport_deriv_subset`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (32): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `AbsolutelyContinuousOnInterval.mono`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IsCompact.measure_lt_top`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LocallyIntegrable.ae_hasDerivAt_integral`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, `MeasureTheory.LocallyIntegrable.sub`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub`, `MeasureTheory.locallyIntegrable_const`, `MeasureTheory.locallyIntegrable_iff`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `intervalIntegrable_iff`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`
- Mathlib.Order (24): `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.not_ge`, `Set.Icc_subset_Icc`, `Set.Ioo_subset_Ioc_self`, `Set.mem_Icc`, `Set.mem_Ioc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIoc_subset_uIcc`, `le_max_left`, `le_max_right`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (14): `Bornology.IsBounded.subset_ball_lt`, `Continuous.continuousAt`, `ContinuousWithinAt.continuousAt`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Icc_mem_nhds`, `IsCompact.isBounded`, `LipschitzWith.const`, `LipschitzWith.lipschitzOnWith`, `continuous_iff_continuousAt`, `image_eq_zero_of_notMem_tsupport`, `isCompact_uIcc`

The proof also uses 276 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
