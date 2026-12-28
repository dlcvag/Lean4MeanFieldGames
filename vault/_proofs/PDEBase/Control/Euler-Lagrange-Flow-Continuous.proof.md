---
note: "Euler-Lagrange-Flow-Continuous"
lean_digest: "sha256:feaa5640747c7b7d9e91391f17ac5ded215483749140bdc747d09ac1052c8a42"
---

<!-- generated:start -->
# Proof of Continuity of the Euler–Lagrange flow

The record of the Lean proof of [[Euler-Lagrange-Flow-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.continuous_eulerLagrangeFlow`, in `PDEBase.Control.EulerLagrangeFlow`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Euler-Lagrange-Curve-Existence-Uniqueness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `le_div_iff₀`, `map_add`, `map_neg`, `map_zero`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (92): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.inner`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `coe_nnnorm`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_one_iff_deriv`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `continuous_norm`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_const`, `differentiable_id`, `dist_zero_right`, `fderiv_comp_add_right`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `is_const_of_deriv_eq_zero`, `lipschitzWith_of_nnnorm_fderiv_le`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Basic (4): `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_le_coe`, `Real.coe_toNNReal'`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (13): `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`, `not_le`
- Mathlib.Topology (22): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.congr`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `Metric.mem_closedBall_self`, `OpenPartialHomeomorph.right_inv`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_lt`
- TauCeti.Analysis (4): `ODE.continuous_globalSolution`, `ODE.eq_globalSolution`, `ODE.globalSolution_zero`, `ODE.hasDerivAt_globalSolution`

The proof also uses 579 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
