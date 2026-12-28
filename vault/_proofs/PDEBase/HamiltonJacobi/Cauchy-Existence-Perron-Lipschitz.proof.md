---
note: "Cauchy-Existence-Perron-Lipschitz"
lean_digest: "sha256:266396b2aadbd686f48d376eb740d747365e2101972a96950218e37c5c5c20b1"
---

<!-- generated:start -->
# Proof of Existence of a Lipschitz viscosity solution of the Cauchy problem by Perron's method

The record of the Lean proof of [[Cauchy-Existence-Perron-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_bounded_uc_viscositySolution_cauchy`, in `PDEBase.HamiltonJacobi.PerronCauchyExistence`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Perron-Subsolutions]]

## Theorems used in the proof

- [[Classical-Solution-Is-Viscosity-Solution]]
- [[Viscosity-Subsolution-Supremum]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (58): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_max_sub_max_le_max`, `abs_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_le`, `abs_zero`, `add_le_add`, `add_mul`, `add_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_lt_iff₀`, `div_pos`, `even_two_mul`, `half_lt_self`, `half_pos`, `inv_lt_zero`, `inv_mul_cancel₀`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonpos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_zero`, `nsmul_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_add_sub_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one'`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (55): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.prodMk`, `ContDiff.sub`, `Continuous.norm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_add`, `HasDerivAt.fun_sub`, `HasDerivAt.prodMk`, `HasDerivAt.tendsto_slope_zero_left`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sub`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub_const`, `IsLocalMax.fderiv_eq_zero`, `PiLp.ext`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `convex_closedBall`, `convex_univ`, `dist_eq_norm`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (9): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Subset.trans`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (39): `Filter.Eventually.and`, `Filter.Eventually.filter_mono`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.mem_Ioi`, `csSup_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_le_iff`, `max_lt_iff`, `min_le_left`, `min_le_right`, `not_le`, `not_lt`
- Mathlib.Topology (77): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.comp_of_eq`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.sub`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.fst_prod_snd`, `ContinuousLinearMap.id_comp`, `ContinuousLinearMap.prod_ext`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.max`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.congr`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.congr`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `Metric.ball_subset_closedBall`, `Metric.continuousOn_iff`, `Metric.eventually_nhds_iff`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `continuousAt_congr`, `continuousAt_const`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_max`, `continuous_snd`, `dist_self`, `eventuallyEq_nhdsWithin_of_eqOn`, `ge_of_tendsto`, `intermediate_value_Icc`, `isCompact_sphere`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `squeeze_zero'`

The proof also uses 513 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
