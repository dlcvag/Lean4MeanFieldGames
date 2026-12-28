---
note: "Scalar-Riccati-Exists-Unique"
lean_digest: "sha256:c06a914a65c36388246d0ac470d61ba63cb48521ad90bdd348e65be9577ad910"
---

<!-- generated:start -->
# Proof of The scalar backward Riccati equation: existence, uniqueness and explicit solution

The record of the Lean proof of [[Scalar-Riccati-Exists-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.scalar_riccati_exists_unique`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`
- `MFG.LinearQuadratic.scalar_riccati_of_pos`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`
- `MFG.LinearQuadratic.scalar_riccati_of_neg`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`
- `MFG.LinearQuadratic.scalar_riccati_of_zero`, in `MFG.LinearQuadratic.ScalarRiccatiVariance`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `OfNat.ofNat_ne_zero`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `div_nonneg`, `div_one`, `div_pos`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (58): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.div`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.div`, `ContDiffOn.mul`, `ContDiffOn.neg`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.div`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivWithinAt.congr_deriv`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.mul`, `HasDerivWithinAt.sub`, `Real.contDiff_cos`, `Real.contDiff_cosh`, `Real.contDiff_sin`, `Real.contDiff_sinh`, `Real.cos_pos_of_mem_Ioo`, `Real.cos_sq_add_sin_sq`, `Real.cosh_pos`, `Real.cosh_sq_sub_sinh_sq`, `Real.exp_pos`, `Real.exp_zero`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_cosh`, `Real.hasDerivAt_sin`, `Real.hasDerivAt_sinh`, `Real.pi_pos`, `Real.sin_nonneg_of_nonneg_of_le_pi`, `Real.sin_pos_of_pos_of_lt_pi`, `Real.sinh_nonneg_iff`, `Real.sinh_pos_iff`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.tan_eq_sin_div_cos`, `Real.tan_zero`, `Real.tanh_eq_sinh_div_cosh`, `Real.tanh_lt_one`, `Real.tanh_zero`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `convex_Icc`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_le_zero_iff`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_same`
- Mathlib.Order (16): `Eq.le`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_antisymm`, `le_max_left`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_left`, `min_le_right`, `not_lt`, `not_lt_of_gt`
- Mathlib.Topology (7): `Continuous.continuousAt`, `Continuous.max`, `Continuous.min`, `ContinuousOn.add`, `ContinuousOn.comp_continuous`, `continuous_const`, `continuous_id`

The proof also uses 341 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
