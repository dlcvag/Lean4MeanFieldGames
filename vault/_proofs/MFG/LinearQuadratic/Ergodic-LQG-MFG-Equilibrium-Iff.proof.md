---
note: "Ergodic-LQG-MFG-Equilibrium-Iff"
lean_digest: "sha256:df8b4b63c8da02a64732e9daee904d81972541d0d95f4d9d69e33623f58746e4"
---

<!-- generated:start -->
# Proof of Classification of centered ergodic LQG MFG equilibria

The record of the Lean proof of [[Ergodic-LQG-MFG-Equilibrium-Iff]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.ergodic_lqg_mfg_equilibrium_iff`, in `MFG.LinearQuadratic.StationaryIsotropic`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `OfNat.ofNat_ne_zero`, `add_eq_zero_iff_eq_neg`, `add_sub_assoc`, `add_sub_cancel_right`, `add_zero`, `div_one`, `div_pos`, `half_pos`, `le_inv_mul_iff₀`, `mul_inv_cancel₀`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `one_pow`, `one_smul`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_eq_zero`, `smul_neg`, `smul_smul`, `smul_zero`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_add_sub_cancel`, `sub_eq_zero_of_eq`, `sub_zero`, `two_ne_zero`, `two_smul`, `zero_add`, `zero_pow`
- Mathlib.Analysis (37): `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `PiLp.norm_single`, `Real.add_one_le_exp`, `Real.continuous_exp`, `Real.exp_add`, `Real.exp_pos`, `Real.inv_rpow`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.rpow_pos_of_pos`, `Real.sq_sqrt`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `continuous_norm`, `finrank_euclideanSpace`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_neg_left`, `inner_self_eq_zero`, `inner_smul_left`, `inner_smul_right`, `inner_zero_left`, `inner_zero_right`, `norm_add_sq_real`, `norm_neg`, `norm_smul`, `norm_zero`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `LinearMap.trace_id`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (16): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.smul`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_neg_eq_self`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub_right_eq_self`, `integral_smul_const`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (7): `Continuous.comp`, `Continuous.mul`, `Continuous.pow`, `Continuous.smul`, `ContinuousLinearMap.ext`, `continuous_const`, `continuous_id`

The proof also uses 464 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
