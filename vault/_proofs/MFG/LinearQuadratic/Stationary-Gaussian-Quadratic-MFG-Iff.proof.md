---
note: "Stationary-Gaussian-Quadratic-MFG-Iff"
lean_digest: "sha256:24d096b1e111988658e3b51eef9b5c83fab63bccd6e75bb98155e37e725bc753"
---

<!-- generated:start -->
# Proof of Characterization of stationary Gaussian-quadratic MFG solutions

The record of the Lean proof of [[Stationary-Gaussian-Quadratic-MFG-Iff]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.LinearQuadratic.stationary_gaussian_quadratic_mfg_iff`, in `MFG.LinearQuadratic.StationaryIsotropic`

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

- [[Stationary-Gaussian-Quadratic-MFG-Exists]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `OfNat.ofNat_ne_zero`, `add_pos'`, `add_zero`, `div_nonpos_of_nonpos_of_nonneg`, `div_one`, `div_pos`, `le_self_pow₀`, `mul_inv_eq_one₀`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_right`, `mul_neg`, `mul_nonneg`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_nonneg`, `neg_nonpos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pow`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_pow`
- Mathlib.Analysis (30): `GaussianFourier.integrable_cexp_neg_mul_sq_norm_add`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `PiLp.norm_single`, `Real.exp_le_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.inv_rpow`, `Real.log_exp`, `Real.log_mul`, `Real.norm_eq_abs`, `Real.one_le_exp`, `Real.pi_pos`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_pos_of_pos`, `Real.sqrt_sq`, `finrank_euclideanSpace`, `gradient.congr_simp`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `inner_smul_left`, `norm_smul`, `norm_zero`
- Mathlib.Data (3): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `LinearMap.trace_id`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (7): `ContinuousLinearMap.integrable_comp`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_sub_right_eq_self`
- Mathlib.Order (9): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 473 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
