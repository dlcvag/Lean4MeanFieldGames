---
note: "Vanishing-Viscosity-Limit"
lean_digest: "sha256:41d9043848763e353bc7c6864f7f05126c92d0edf3635ea3466d41baa3af2b8a"
---

<!-- generated:start -->
# Proof of Vanishing viscosity limits are viscosity solutions

The record of the Lean proof of [[Vanishing-Viscosity-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySolution_of_vanishing_viscosity`, in `PDEBase.HamiltonJacobi.VanishingViscosity`
- `PDEBase.HamiltonJacobi.exists_vanishing_viscosity_limit`, in `PDEBase.HamiltonJacobi.VanishingViscosity`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Viscosity-Smooth-Test-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (55): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_nonpos`, `Nat.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_comm`, `abs_zero`, `add_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_pos`, `even_two_mul`, `exists_nat_one_div_lt`, `half_lt_self`, `half_pos`, `le_abs_self`, `map_zero`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_ne_zero`, `pow_one`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_pos`, `sub_self`, `sub_zero`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (78): `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.neg`, `ContDiff.norm_sq`, `ContDiff.pow`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiffAt.comp`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.continuousAt_iteratedFDeriv`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `ContDiffAt.laplacian_sub`, `ContDiffAt.neg`, `ContDiffAt.of_le`, `ContDiffAt.sub`, `ContDiffOn.add`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContinuousLinearMap.hasFDerivAt`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `DifferentiableAt.continuousAt`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.neg`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.clm_apply`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.fun_sub`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub_const`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `InnerProductSpace.laplacian_neg`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_snd`, `convex_univ`, `deriv.neg`, `dist_eq_norm`, `dist_zero_right`, `exists_deriv_eq_slope`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_snd`, `isLocalMin_of_deriv_deriv_pos`, `iteratedFDeriv_two_apply`, `norm_nonneg`, `norm_pos_iff`, `norm_sub_norm_le`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (12): `Matrix.cons_val_fin_one`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Subset.rfl`, `Set.Subset.trans`, `Set.eq_empty_or_nonempty`, `Set.mem_univ`, `Set.mk_mem_prod`, `Set.prod_mono`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (39): `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioi_subset_Ici_self`, `StrictMono.comp`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `eq_or_lt_of_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_max_le_left`, `le_of_max_le_right`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne'`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le`, `max_lt_iff`, `min_le_left`, `min_le_right`, `not_le`, `strictMono_id`, `strictMono_nat_of_lt_succ`
- Mathlib.Topology (85): `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.comp`, `ContinuousAt.const_mul`, `ContinuousAt.fun_pow`, `ContinuousAt.sub`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `ContinuousWithinAt.tendsto`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.limUnder_eq`, `Filter.Tendsto.mul`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsLocalMax.eq_1`, `IsLocalMaxOn.isLocalMax`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.equicontinuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Metric.tendstoLocallyUniformlyOn_iff`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_atTop`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoLocallyUniformlyOn.continuousOn`, `TendstoLocallyUniformlyOn.mono`, `TendstoLocallyUniformlyOn.tendsto_at`, `TendstoUniformlyOn.tendsto_at`, `continuousAt_congr`, `continuousAt_id'`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_snd`, `continuous_subtype_val`, `dist_comm`, `dist_neg_neg`, `dist_self`, `eventually_nhdsWithin_iff`, `isCompact_iff_compactSpace`, `isCompact_sphere`, `isOpen_Ioi`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `mem_nhdsWithin`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `subset_closure`, `tendstoLocallyUniformlyOn_iff_forall_isCompact`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_nhds_unique`

The proof also uses 570 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
