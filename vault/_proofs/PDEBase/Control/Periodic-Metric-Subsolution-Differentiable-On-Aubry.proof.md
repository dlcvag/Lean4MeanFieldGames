---
note: "Periodic-Metric-Subsolution-Differentiable-On-Aubry"
lean_digest: "sha256:489b3bdbb63fec035d1b72bfcaa4a1c4f1f025442231a7c936f52d8ad8120d03"
---

<!-- generated:start -->
# Proof of S(·, y) is differentiable at y on the projected Aubry set

The record of the Lean proof of [[Periodic-Metric-Subsolution-Differentiable-On-Aubry]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.differentiableAt_periodicMetricSubsolution`, in `PDEBase.Control.AubryLagrangian`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Admissible-Subsolution-Levels]]
- [[Calibrated-Curve]]
- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Periodic-Coercive-Hamiltonian]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Aubry-Calibrated-Line]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `le_div_iff₀`, `map_neg`, `map_zero`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (75): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_const`, `differentiable_id`, `dist_zero_right`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `inner_gradient_left`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`
- Mathlib.Basic (4): `ExistsUnique.exists`, `ExistsUnique.unique`, `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `csSup_le`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `Metric.mem_closedBall_self`, `OpenPartialHomeomorph.right_inv`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_comm`, `isCompact_univ_pi`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 572 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
