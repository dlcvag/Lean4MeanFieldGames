---
note: "Backward-Characteristic-Rate"
lean_digest: "sha256:35c11156a63c541001da38e6c21ce8f1c2810776b16ded116e78c5f528c273a9"
---

<!-- generated:start -->
# Proof of Rate |t|^(-1/2) for the average velocity of backward characteristics

The record of the Lean proof of [[Backward-Characteristic-Rate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_of_secondOrder`, in `PDEBase.HamiltonJacobi.BackwardCharacteristicsRate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Backward-Characteristic]]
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
- [[Tonelli-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (69): `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_neg`, `abs_of_nonneg`, `add_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `conj_trivial`, `div_div`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_neg`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `inv_le_comm₀`, `inv_neg`, `inv_nonneg`, `inv_pos`, `inv_pos_of_pos`, `inv_pow`, `le_abs_self`, `le_div_iff₀`, `map_sub`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_mul`, `neg_mul_neg`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_neg`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (84): `Asymptotics.IsLittleO.def`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.le_opNorm₂`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.derivWithin`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_left`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `norm_inv`, `norm_le_norm_add_norm_sub'`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_pow`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `uniqueDiffOn_Iic`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`
- Mathlib.Data (11): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (14): `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.add`, `IntervalIntegrable.congr_uIoo`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`
- Mathlib.Order (32): `Filter.Tendsto.eventually`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Icc_subset_Iic_self`, `Set.Iio_subset_Iic_self`, `Set.uIcc_of_le`, `Set.uIoo_of_le`, `ciSup_le`, `le_ciSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (25): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.mono`, `Iic_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `LipschitzWith.dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 596 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
