---
note: "Front-Propagation-Cone-Bound"
lean_digest: "sha256:968c0b706d5d5278592222e07f0e90dc69088699d354dcd069a6f1b5232e9ead"
---

<!-- generated:start -->
# Proof of Cone bound for the front-propagation equation

The record of the Lean proof of [[Front-Propagation-Cone-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySubsolution_nonpos_in_cone`, in `PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

## Theorems used in the proof

- [[Classical-Solution-Is-Viscosity-Solution]]
- [[Viscosity-Comparison-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_mul`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_apply`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_one`, `div_nonneg`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_pos`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_lt_sub_right`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_smul`, `zero_add`
- Mathlib.Analysis (46): `DifferentiableAt.congr_of_eventuallyEq`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.fun_add`, `HasDerivAt.pow`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasStrictFDerivAt.hasFDerivAt`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_sq`, `abs_norm_sub_norm_le`, `deriv_const`, `differentiableAt_const`, `dist_eq_norm`, `dist_zero_right`, `fderiv_const_apply`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope_zero`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `hasStrictFDerivAt_norm_sq`, `innerSL_apply_norm`, `lipschitzWith_of_nnnorm_deriv_le`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.image_mono`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (30): `Filter.Tendsto.eventually`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_subset_Icc_right`, `Set.Ioo_subset_Ioo_right`, `eq_or_lt_of_le`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (28): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousAt`, `Continuous.prodMk`, `ContinuousAt.tendsto`, `ContinuousLinearMap.ext`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.comp`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_mem_nhds`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.tendsto_nhdsWithin_nhds`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_id`, `isOpen_Iio`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`

The proof also uses 450 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
