---
note: "Ergodic-LQG-MFG-Isotropic-Exists"
lean_digest: "sha256:7d23bec836e5c9c692b67873b8c7c28bbb0bf94b331a02e53cc0980ee2d54743"
---

<!-- generated:start -->
# Proof of Existence of an isotropic ergodic LQG MFG equilibrium

The record of the Lean proof of [[Ergodic-LQG-MFG-Isotropic-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.ergodic_lqg_mfg_isotropic_exists`, in `MFG.LinearQuadratic.StationaryIsotropic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Gibbs-Boltzmann-Stationary-Fokker-Planck]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `add_eq_zero_iff_eq_neg`, `add_zero`, `div_one`, `div_pos`, `half_pos`, `le_inv_mul_iff₀`, `mul_inv_cancel₀`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_eq_zero`, `smul_neg`, `smul_smul`, `smul_zero`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_zero`, `two_ne_zero`, `two_smul`, `zero_add`
- Mathlib.Analysis (38): `ContDiff.comp`, `ContDiff.div_const`, `ContDiff.inner`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `Real.add_one_le_exp`, `Real.contDiff_exp`, `Real.continuous_exp`, `Real.exp_add`, `Real.exp_pos`, `Real.inv_rpow`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.rpow_pos_of_pos`, `Real.sq_sqrt`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `contDiff_const`, `contDiff_id`, `continuous_norm`, `finrank_euclideanSpace`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_smul_left`, `norm_neg`, `norm_smul`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `LinearMap.trace_id`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (16): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.smul`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_neg_eq_self`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub_right_eq_self`, `integral_smul_const`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (7): `Continuous.comp`, `Continuous.mul`, `Continuous.pow`, `Continuous.smul`, `ContinuousLinearMap.ext`, `continuous_const`, `continuous_id`

The proof also uses 454 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
