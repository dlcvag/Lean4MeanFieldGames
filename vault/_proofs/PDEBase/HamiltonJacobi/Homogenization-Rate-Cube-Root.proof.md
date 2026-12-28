---
note: "Homogenization-Rate-Cube-Root"
lean_digest: "sha256:5278a42c8908d2ed04fe0fa79ae30e597ddcd37b0f0cc52da6fa396dc6789962"
---

<!-- generated:start -->
# Proof of Rate eps^(1/3) in periodic homogenization of the Cauchy problem (Capuzzo-Dolcetta and Ishii)

The record of the Lean proof of [[Homogenization-Rate-Cube-Root]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.homogenization_rate_cube_root`, in `PDEBase.HamiltonJacobi.HomogenizationRate`

## Prerequisites

### Used in the statement

- [[Bounded-Lipschitz-On-Strips]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Discounted-Cell-Solution]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Periodic-Homogenization-Oscillating-Uniform]]
- [[Periodic-Homogenization-Existence]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Characterization]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Effective-Hamiltonian-Properties]]
- [[Discounted-Cell-Solution-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (95): `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_smul`, `add_sub_cancel_left`, `add_zero`, `div_eq_inv_mul`, `div_le_iff₀`, `div_le_one`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `lt_div_iff₀`, `map_add`, `map_neg`, `map_sub`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_add`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_sub`, `neg_sub_neg`, `neg_zero`, `nsmul_eq_mul`, `one_apply_eq_self`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_le_one₀`, `pow_le_pow_left₀`, `pow_pos`, `smul_apply`, `smul_inv_smul₀`, `smul_neg`, `smul_smul`, `smul_sub`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_nonneg`, `sub_self`, `sub_sub`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (85): `Asymptotics.IsLittleO.def`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.pow`, `ContDiff.sqrt`, `ContDiff.sub`, `Continuous.norm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `Convex.prod`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.pow`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_add`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sqrt`, `HasFDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.symm_apply_apply`, `LipschitzWith.neg`, `PiLp.norm_apply_le`, `Prod.norm_def`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.sqrt_one`, `Real.sqrt_pos`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_norm_sq`, `contDiff_snd`, `convex_closedBall`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasFDerivAt_snd`, `innerSL_apply_apply`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_inv`, `norm_map`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (12): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.inter_subset_left`, `Set.mem_prod`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (39): `Eq.ge`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Ioi_self`, `Set.mem_Ici`, `isMaxOn_iff`, `le_antisymm`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_min`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_le_iff`, `max_lt_iff`, `min_eq_left`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (86): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_const_smul`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.preimage_isClosed_of_isClosed`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `IsClosed.inter`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Isometry.uniformContinuous`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.continuousOn_iff`, `Metric.eventually_nhds_iff`, `Metric.isBounded_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.const_smul`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuousOn_const`, `continuous_add`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `eventually_nhdsWithin_of_forall`, `isClosed_Ici`, `isClosed_le`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 603 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
