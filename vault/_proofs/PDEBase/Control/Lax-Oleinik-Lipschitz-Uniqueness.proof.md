---
note: "Lax-Oleinik-Lipschitz-Uniqueness"
lean_digest: "sha256:377d55db662c549930700cc441ec7667ce5777925ecd8322577a05c053628c0d"
---

<!-- generated:start -->
# Proof of Lipschitz regularity and uniqueness for the Lax–Oleinik semigroup

The record of the Lean proof of [[Lax-Oleinik-Lipschitz-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.laxOleinikSemigroup_lipschitz`, in `PDEBase.Control.LaxOleinikLipschitz`
- `PDEBase.Control.laxOleinikSemigroup_unique_of_lipschitz`, in `PDEBase.Control.LaxOleinikLipschitz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
- [[Lagrangian-Gradients]]
- [[Lax-Oleinik-Semigroup]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]

## Theorems used in the proof

- [[Lax-Oleinik-Semigroup-Properties]]
- [[Lax-Oleinik-Viscosity-Solution]]
- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Cauchy-Lipschitz-Estimates]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (59): `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_of_nonneg`, `abs_sub`, `abs_sub_comm`, `add_le_add`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `le_abs_self`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (80): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `inner_gradient_left`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`
- Mathlib.Basic (3): `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_nonneg`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (11): `IntervalIntegrable.const_mul`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm`
- Mathlib.Order (22): `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciSup_le`, `csInf_le`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (41): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Isometry.uniformContinuous`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.prodMap`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`, `uniformContinuous_id`

The proof also uses 598 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
