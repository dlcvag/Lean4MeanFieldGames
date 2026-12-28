---
note: "Backward-Characteristic-Differentiability"
lean_digest: "sha256:da6412c38f2966a2d586384f68162157c98bf134f4122d880d05e29876187083"
---

<!-- generated:start -->
# Proof of Solutions of the cell problem are differentiable along backward characteristics

The record of the Lean proof of [[Backward-Characteristic-Differentiability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.differentiableAt_backwardCharacteristic`, in `PDEBase.Control.AubryLagrangian`

## Prerequisites

### Used in the statement

- [[Calibrated-Curve]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Frechet-Differentials-Differentiability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (63): `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_pos`, `add_apply`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `le_abs_self`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (120): `Asymptotics.IsLittleO.def`, `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.clm_comp`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivAt.unique`, `HasDerivWithinAt.derivWithin`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_add`, `HasFDerivAt.const_smul`, `HasFDerivAt.const_sub`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasFDerivAt.unique`, `HasStrictDerivAt.hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMax.fderiv_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `deriv_comp_add_const`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_iff_tendsto_slope`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasFDerivAt_prodMk_right`, `inner_add_left`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `uniqueDiffOn_Icc`
- Mathlib.Basic (3): `ExistsUnique.exists`, `ExistsUnique.unique`, `Real.le_coe_toNNReal`
- Mathlib.Data (11): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.ext`, `Set.mem_prod`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (14): `Continuous.integral_hasStrictDerivAt`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter`, `Set.Countable.ae_notMem`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_same`, `measurableSet_Ioc`
- Mathlib.Order (43): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciSup_le`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `subset_rfl`
- Mathlib.Topology (52): `Continuous.add`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_const_smul`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `ContinuousOn.smul`, `Icc_mem_nhds`, `Iic_mem_nhds`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_mem_nhds`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `UniformContinuousOn.mono`, `continuousOn_const`, `continuousOn_snd`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_snd`, `dist_comm`, `dist_sub_right`, `ge_of_tendsto`, `isCompact_univ_pi`, `isOpen_Ioo`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `tendsto_sub_nhds_zero_iff`

The proof also uses 659 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
