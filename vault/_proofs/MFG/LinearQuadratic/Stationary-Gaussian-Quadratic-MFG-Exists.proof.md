---
note: "Stationary-Gaussian-Quadratic-MFG-Exists"
lean_digest: "sha256:d64d91f0fafe0ba6404fd00477a12b6355045002bbd84ca04ea93b35f062b420"
---

<!-- generated:start -->
# Proof of Existence of a stationary Gaussian-quadratic MFG solution

The record of the Lean proof of [[Stationary-Gaussian-Quadratic-MFG-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_exists`, in `MFG.LinearQuadratic.StationaryIsotropic`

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

- Mathlib.Algebra (21): `add_zero`, `div_one`, `div_pos`, `mul_inv_cancel₀`, `mul_neg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (36): `ContDiff.comp`, `ContDiff.div_const`, `ContDiff.inner`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `Real.contDiff_exp`, `Real.exp_pos`, `Real.inv_rpow`, `Real.log_exp`, `Real.log_mul`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.rpow_pos_of_pos`, `Real.sq_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_sq`, `contDiff_const`, `contDiff_id`, `finrank_euclideanSpace`, `gradient.congr_simp`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_smul_left`, `norm_smul`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `LinearMap.trace_id`
- Mathlib.MeasureTheory (6): `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_sub_right_eq_self`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 460 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
