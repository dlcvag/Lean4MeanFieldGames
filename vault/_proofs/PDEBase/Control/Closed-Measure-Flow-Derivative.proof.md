---
note: "Closed-Measure-Flow-Derivative"
lean_digest: "sha256:3382a4093da10edd9b320f99e390056e53d8502155f337e50b73dcb7ec8d85de"
---

<!-- generated:start -->
# Proof of Closed measures: the derivative at 0 of integrals along the flow vanishes

The record of the Lean proof of [[Closed-Measure-Flow-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.hasDerivAt_integral_flow_closedMeasure`, in `PDEBase.Control.MatherMeasures`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Phase-Space]]
- [[Closed-Measure]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Euler-Lagrange-Flow-Continuous]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (49): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_le_of_sq_le_sq`, `abs_of_nonneg`, `add_le_add`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `map_add`, `map_neg`, `map_zero`, `mul_le_mul`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (85): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.inner`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_const`, `differentiable_id`, `dist_zero_right`, `fderiv_comp_add_right`, `fderiv_fun_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `is_const_of_deriv_eq_zero`, `norm_eq_zero`, `norm_inner_le_norm`, `norm_neg`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Basic (2): `ExistsUnique.exists`, `ExistsUnique.unique`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Subtype.prop`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (15): `Continuous.measurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableEquiv.measurable`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_const`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (17): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.ext`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `Metric.mem_closedBall_self`, `OpenPartialHomeomorph.right_inv`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 588 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
