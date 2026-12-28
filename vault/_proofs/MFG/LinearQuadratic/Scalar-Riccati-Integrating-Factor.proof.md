---
note: "Scalar-Riccati-Integrating-Factor"
lean_digest: "sha256:611d1ce544e62e443b7007e7eaf901b821b3a57c662cbbfb022614a01f979c47"
---

<!-- generated:start -->
# Proof of Closed form of the integrating factor of the scalar Riccati solution

The record of the Lean proof of [[Scalar-Riccati-Integrating-Factor]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.scalar_riccati_factor_of_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`
- `MFG.LinearQuadratic.scalar_riccati_factor_of_neg`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `OfNat.ofNat_ne_zero`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `div_one`, `div_pos`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (62): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.div`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.div`, `ContDiffOn.mul`, `ContDiffOn.neg`, `Convex.affine_preimage`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `Convex.ordConnected`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.div`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.log`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivWithinAt.congr_deriv`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.mul`, `HasDerivWithinAt.sub`, `Real.contDiff_cos`, `Real.contDiff_cosh`, `Real.contDiff_sin`, `Real.contDiff_sinh`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.cos_pos_of_mem_Ioo`, `Real.cos_sq_add_sin_sq`, `Real.cosh_pos`, `Real.cosh_sq_sub_sinh_sq`, `Real.exp_log`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sin`, `Real.hasDerivAt_sinh`, `Real.log_div`, `Real.pi_pos`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.tan_eq_sin_div_cos`, `Real.tan_zero`, `Real.tanh_eq_sinh_div_cosh`, `Real.tanh_zero`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `convex_Icc`, `convex_Ioo`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_le_zero_iff`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (10): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.neg`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`
- Mathlib.Order (15): `Eq.le`, `LT.lt.le`, `LT.lt.ne'`, `Set.OrdConnected.uIcc_subset`, `Set.uIcc_subset_Icc`, `le_antisymm`, `le_max_left`, `le_rfl`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_left`, `min_le_right`, `not_lt`, `not_lt_of_gt`
- Mathlib.Topology (17): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.sub`, `ContinuousOn.add`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.div`, `ContinuousOn.mul`, `ContinuousOn.neg`, `continuousOn_const`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`

The proof also uses 355 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
