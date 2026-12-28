---
note: "Static-Viscous-Rate"
lean_digest: "sha256:0100748d74e9be8d69396ff60f432c04d80a7a66beaef8b220df3128f64fd197"
---

<!-- generated:start -->
# Proof of Rate $\sqrt{\varepsilon}$ of the vanishing viscosity approximation of the static problem

The record of the Lean proof of [[Static-Viscous-Rate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.tran_theorem_1_42`, in `PDEBase.HamiltonJacobi.StaticViscousFinal`
- `PDEBase.HamiltonJacobi.tran_theorem_1_42_plain`, in `PDEBase.HamiltonJacobi.StaticViscousFinal`

## Prerequisites

### Used in the statement

- [[Bounded-Hamiltonian]]
- [[Bernstein-Coercivity]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Vanishing-Viscosity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (66): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_neg_distrib`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_neg`, `abs_of_pos`, `add_apply`, `add_le_add`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_eq_iff`, `div_le_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_pos`, `inv_pos_of_pos`, `le_abs_self`, `le_of_forall_pos_le_add`, `map_sub`, `map_zero`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_ne_zero`, `pow_one`, `pow_pos`, `smul_add`, `smul_apply`, `sq_nonneg`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (88): `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.norm_sq`, `ContDiff.of_le`, `ContDiff.sqrt`, `ContDiff.sub`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `Continuous.norm`, `ContinuousLinearMap.hasFDerivAt`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `Convex.prod`, `DifferentiableAt.const_mul`, `DifferentiableAt.continuousAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.clm_apply`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_add`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.smul`, `HasFDerivAt.sqrt`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `InnerProductSpace.toDual_symm_apply`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `PiLp.norm_single`, `Prod.norm_def`, `Real.le_sqrt_of_sq_le`, `Real.mul_self_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_pos`, `contDiff_const`, `contDiff_id`, `convex_closedBall`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `ext_inner_right`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_neg`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_inv`, `hasDerivAt_pow`, `hasFDerivAt_id`, `inner_add_left`, `inner_neg_left`, `inner_self_eq_norm_sq_to_K`, `inner_sub_left`, `isLocalMin_of_deriv_deriv_pos`, `norm_iteratedFDeriv_fderiv`, `norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_zero`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `tendsto_norm_cocompact_atTop`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (6): `Fintype.card_fin`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`
- Mathlib.Order (26): `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atBot_add_const_left`, `Filter.tendsto_atBot_mono`, `Filter.tendsto_neg_atTop_atBot`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_ne'`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `sup_of_le_left`, `sup_of_le_right`
- Mathlib.Topology (33): `Continuous.comp'`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.exists_forall_ge`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.tendsto`, `ContinuousAt.const_mul`, `ContinuousAt.fun_pow`, `ContinuousAt.sub`, `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_apply`, `ContinuousLinearMap.smul_apply`, `Filter.Eventually.self_of_nhds`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`, `continuousAt_id'`, `continuous_add`, `continuous_const`, `continuous_id'`, `isOpen_univ`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 603 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
