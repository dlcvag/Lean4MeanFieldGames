---
note: "Comparison-With-Static-Lipschitz-Function"
lean_digest: "sha256:b9150a00d3f00cd01210a51c9f0d80dcda07a2860c191182861fd441f9e7c319"
---

<!-- generated:start -->
# Proof of Comparison of a time-dependent solution with a separated static Lipschitz function

The record of the Lean proof of [[Comparison-With-Static-Lipschitz-Function]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_supersolution`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`
- `PDEBase.HamiltonJacobi.viscosity_comparison_of_static_lipschitz_subsolution`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianLargeTime`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (72): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `OfNat.ofNat_ne_zero`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_nonneg`, `abs_of_pos`, `add_apply`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_eq_inv_mul`, `div_eq_mul_inv`, `div_le_iff₀`, `div_le_one`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `half_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_mul_le_mul_right`, `map_add`, `map_neg`, `map_sub`, `mul_div_assoc'`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_le_abs`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_apply_eq_self`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `pow_lt_pow_left₀`, `pow_ne_zero`, `pow_pos`, `smul_add`, `smul_apply`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_ne_zero`, `two_smul`, `zero_add`, `zero_div`, `zero_pow`
- Mathlib.Analysis (61): `Asymptotics.isLittleO_iff`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.div_const`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.sub`, `Continuous.norm`, `Continuous.rexp`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.sub_const`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `LinearIsometryEquiv.symm_apply_eq`, `Real.add_one_le_exp`, `Real.contDiff_exp`, `Real.exp_neg`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `dist_eq_norm`, `dist_zero_right`, `fderiv_fun_neg`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasFDerivAt_snd`, `inner_neg_left`, `inner_zero_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Subset.antisymm`, `Set.image_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (57): `Bornology.IsBounded.subset_closedBall`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.tendsto`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.comp`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsLocalMax.isLocalMaxOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `Metric.isBounded_iff_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.neg`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuousOn_fst`, `continuous_add`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `dist_comm`, `dist_neg_neg`, `isOpen_Ioo`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_fst`, `uniformContinuous_neg`, `uniformContinuous_snd`

The proof also uses 502 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
