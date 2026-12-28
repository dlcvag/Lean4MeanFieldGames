---
note: "Interval-C1-Endpoint-Bound"
lean_digest: "sha256:23264d95810f0bb208387b9e23bd4fae73b198f89c60b3d651926fd1e8f5f292"
---

<!-- generated:start -->
# Proof of Endpoint bound for C1 functions on an interval

The record of the Lean proof of [[Interval-C1-Endpoint-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_c1_endpoint_bound`, in `AnalysisBase.Sobolev.BoxTrace`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `abs_nonneg`, `abs_sub`, `add_le_add_right`, `div_eq_inv_mul`, `div_eq_mul_inv`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_nonneg`, `le_div_iff₀'`, `mul_le_mul_of_nonneg_left`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_pos`, `zero_lt_one`
- Mathlib.Analysis (18): `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContinuousOn.rpow_const`, `ConvexOn.map_set_average_le`, `DifferentiableAt.hasDerivAt`, `NNReal.rpow_add_le_mul_rpow_add_rpow`, `Real.inv_rpow`, `Real.mul_rpow`, `Real.rpow_le_rpow`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `convexOn_rpow`, `derivWithin_of_mem_nhds`, `enorm_ne_top`, `uniqueDiffOn_Icc`
- Mathlib.Basic (3): `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_empty`
- Mathlib.MeasureTheory (25): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.norm`, `MeasureTheory.IntegrableOn.congr_fun_ae`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_nonneg`, `Real.volume_Icc`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (10): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Icc_right`, `le_of_lt`, `le_rfl`, `lt_of_lt_of_le`
- Mathlib.Topology (5): `ContinuousOn.abs`, `ContinuousOn.mono`, `Icc_mem_nhds`, `continuousOn_id`, `isClosed_Ici`

The proof also uses 263 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
