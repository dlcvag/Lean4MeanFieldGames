---
note: "Lipschitz-Subsolution-Characterization"
lean_digest: "sha256:fef297699d38100b6468a3aa94d1d99d0bf3119880642af95ddefbddee3ef23d"
---

<!-- generated:start -->
# Proof of Three characterizations of Lipschitz subsolutions of the cell problem

The record of the Lean proof of [[Lipschitz-Subsolution-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_tfae_action_inequality`, in `PDEBase.HamiltonJacobi.ActionInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Superdifferential-Within]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Convex-Subsolution-Ae-Characterization]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]
- [[Action-Inequality-Lipschitz-Curves]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Right.add_pos_of_nonneg_of_pos`, `abs_mul`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub`, `add_mul`, `add_smul`, `add_sub_add_left_eq_sub`, `add_zero`, `div_le_div_of_nonneg_right`, `div_one`, `half_lt_self`, `half_pos`, `inv_neg`, `le_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_mul`, `neg_ne_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_div_nonneg`, `one_div_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_smul`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (22): `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `LipschitzWith.ae_differentiableAt`, `Real.norm_eq_abs`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `gradient.eq_1`, `hasDerivAt_id'`, `hasDerivAt_iff_tendsto_slope_zero`, `inner_add_left`, `inner_smul_right`, `mem_ball_zero_iff`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `real_inner_comm`
- Mathlib.Data (4): `List.tfae_of_cycle`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (5): `Continuous.intervalIntegrable`, `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (20): `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.uIoc_of_le`, `ciSup_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (39): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.prodMk`, `Continuous.smul`, `ContinuousAt.tendsto`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `Ioo_mem_nhdsGT`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.continuousAt_iff`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.tendsto_nhds`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `eventually_nhdsWithin_of_forall`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 407 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
