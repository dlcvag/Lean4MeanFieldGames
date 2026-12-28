---
note: "Lax-Oleinik-Viscosity-Solution"
lean_digest: "sha256:873edd934acc7202d6aeb3be3ce1c47ec31aa910c6d4500d2351d64bc7a6ecf3"
---

<!-- generated:start -->
# Proof of The Lax–Oleinik semigroup is a viscosity solution of the Cauchy problem

The record of the Lean proof of [[Lax-Oleinik-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.laxOleinikSemigroup_isViscositySolution`, in `PDEBase.Control.LaxOleinikViscosity`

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
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]
- [[Cauchy-Value-Viscosity-Solution]]
- [[Lax-Oleinik-Semigroup-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (60): `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `OfNat.ofNat_ne_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_nonneg`, `abs_of_pos`, `abs_sub`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `injective_iff_map_eq_zero`, `le_abs_self`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (84): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `inner_add_left`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (2): `ExistsUnique.exists`, `ExistsUnique.unique`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (5): `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_zero`
- Mathlib.Order (30): `Eq.le`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.trans_le`, `Set.uIcc_of_le`, `ciSup_le`, `csInf_le`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (31): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.continuousOn_iff`, `Metric.continuous_iff`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`

The proof also uses 600 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
