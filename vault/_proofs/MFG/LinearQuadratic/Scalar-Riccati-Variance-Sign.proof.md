---
note: "Scalar-Riccati-Variance-Sign"
lean_digest: "sha256:2cf0b44367b58ade813b226e377669a1e28860126967f9968534161709383552"
---

<!-- generated:start -->
# Proof of Sign of the variance attached to the scalar Riccati equation

The record of the Lean proof of [[Scalar-Riccati-Variance-Sign]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.scalar_riccati_variance_nonneg_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (40): `OfNat.ofNat_ne_zero`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `add_nonneg`, `add_zero`, `div_one`, `div_pos`, `inv_ne_zero`, `inv_one`, `inv_pos`, `inv_pow`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_mul_neg`, `neg_neg`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_ne_zero`, `pow_one`, `pow_pos`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (68): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.div`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.div`, `ContDiffOn.mul`, `ContDiffOn.neg`, `Convex.affine_preimage`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `Convex.ordConnected`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.div`, `HasDerivAt.div_const`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inv`, `HasDerivAt.log`, `HasDerivAt.mul`, `HasDerivAt.neg`, `HasDerivAt.pow`, `HasDerivAt.sub`, `HasDerivWithinAt.congr_deriv`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.mul`, `HasDerivWithinAt.sub`, `Real.contDiff_cos`, `Real.contDiff_cosh`, `Real.contDiff_sin`, `Real.contDiff_sinh`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.cos_pos_of_mem_Ioo`, `Real.cos_sq_add_sin_sq`, `Real.cosh_pos`, `Real.cosh_sq_sub_sinh_sq`, `Real.exp_log`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sin`, `Real.hasDerivAt_sinh`, `Real.log_div`, `Real.pi_pos`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.tan_eq_sin_div_cos`, `Real.tan_zero`, `Real.tanh_eq_sinh_div_cosh`, `Real.tanh_zero`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `convex_Icc`, `convex_Ioo`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_le_zero_iff`, `norm_zero`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`
- Mathlib.MeasureTheory (15): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter`, `IntervalIntegrable.neg`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_pos`, `intervalIntegral.integral_same`, `intervalIntegral.integral_zero`
- Mathlib.Order (21): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.OrdConnected.uIcc_subset`, `le_antisymm`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_left`, `min_le_right`, `ne_of_gt`, `not_lt`, `not_lt_of_gt`
- Mathlib.Topology (23): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.inv₀`, `ContinuousAt.pow`, `ContinuousOn.add`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.div`, `ContinuousOn.mul`, `ContinuousOn.neg`, `IsOpen.inter`, `IsOpen.mem_nhds`, `continuousOn_const`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `isOpen_lt`

The proof also uses 398 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
