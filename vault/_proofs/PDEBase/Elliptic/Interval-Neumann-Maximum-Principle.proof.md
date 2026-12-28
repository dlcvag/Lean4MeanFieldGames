---
note: "Interval-Neumann-Maximum-Principle"
lean_digest: "sha256:3c4dd76ab5f57113fc2ef6752813ba8ce32b2d35babc006304988a48db882198"
---

<!-- generated:start -->
# Proof of Maximum principle for the Neumann problem on (0, 1)

The record of the Lean proof of [[Interval-Neumann-Maximum-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_neumann_maximum_principle`, in `PDEBase.Elliptic.IntervalMaximumPrinciple`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Interval-Sobolev-Chain-Rule]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `abs_lt`, `abs_neg`, `abs_sub_pos`, `mul_nonneg`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_le_neg`, `neg_le_neg_iff`, `neg_mul`, `one_le_two`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (8): `ContDiff.continuous`, `HasDerivAt.comp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.sub_const`, `contDiff_one_iff_deriv`, `enorm_ne_top`, `hasDerivAt_id`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (23): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.intervalIntegrable_of_Icc`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.neg`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_nonpos_of_ae`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Ioo`
- Mathlib.Order (26): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_ge`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_min`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_lt_iff`, `min_eq_left`, `min_le_left`, `min_le_right`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.sub`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.sub`, `Metric.continuousWithinAt_iff`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`

The proof also uses 298 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
