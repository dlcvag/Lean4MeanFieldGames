---
note: "Heat-Kernel-Smoothness-And-PDE"
lean_digest: "sha256:6381b20ec52dcbc96f59407164710521b8aa3b02886534aca6c6ddea4bee7bac"
---

<!-- generated:start -->
# Proof of Smoothness, positivity, integrability, and heat equation for the fundamental solution

The record of the Lean proof of [[Heat-Kernel-Smoothness-And-PDE]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.heatKernel_pos`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatKernel_nonneg`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.integrable_heatKernel`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatKernel_contDiffOn`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatKernel_heat_eq`, in `PDEBase.Parabolic.HeatCauchy`

## Prerequisites

### Used in the statement

- [[Heat-Kernel]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_div`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Real.ringHom_apply`, `add_apply`, `div_one`, `div_pos`, `mul_neg`, `mul_one`, `mul_pos`, `neg_div`, `neg_mul`, `neg_mul_neg`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pow`, `smul_apply`, `sq_abs`, `sub_self`, `zero_ne_one`
- Mathlib.Analysis (39): `ContDiffAt.contDiffWithinAt`, `ContDiffAt.div`, `ContDiffAt.exp`, `ContDiffAt.mul`, `ContDiffAt.neg`, `ContDiffAt.norm_sq`, `ContDiffAt.rpow_const_of_ne`, `ContinuousLinearMap.hasFDerivAt`, `EuclideanSpace.inner_single_right`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.exp`, `HasDerivAt.mul`, `HasDerivAt.rpow_const`, `HasFDerivAt.const_mul`, `HasFDerivAt.exp`, `HasFDerivAt.fderiv`, `HasFDerivAt.smul`, `HasStrictFDerivAt.hasFDerivAt`, `PiLp.norm_single`, `PiLp.norm_sq_eq_of_L2`, `Real.exp_pos`, `Real.pi_ne_zero`, `Real.pi_pos`, `Real.rpow_add`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `Real.rpow_zero`, `contDiffAt_const`, `contDiffAt_fst`, `contDiffAt_snd`, `finrank_euclideanSpace`, `hasDerivAt_id`, `hasDerivAt_inv`, `hasStrictFDerivAt_norm_sq`, `inner_self_eq_norm_sq_to_K`
- Mathlib.Data (4): `Finset.card_fin`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (2): `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_undef`
- Mathlib.Order (3): `LT.lt.le`, `LT.lt.ne'`, `ne_of_gt`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 381 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
