---
note: "Cauchy-Lipschitz-Estimates"
lean_digest: "sha256:6fc178412190adc5ecb3d5d7eaf5263a2349d1778f33a84cf5b3ac47b74dc6d8"
---

<!-- generated:start -->
# Proof of Lipschitz estimates in time and space for the Cauchy problem

The record of the Lean proof of [[Cauchy-Lipschitz-Estimates]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cauchy_time_lipschitz_of_barriers`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`
- `PDEBase.HamiltonJacobi.cauchy_space_lipschitz_of_time_lipschitz`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`
- `PDEBase.HamiltonJacobi.cauchy_lipschitz_of_barriers_coercive`, in `PDEBase.HamiltonJacobi.CauchyLipschitz`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Viscosity-Comparison-Cauchy]]
- [[Viscosity-Solution-Translation-Invariance]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (58): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `div_eq_mul_inv`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_sub`, `mul_assoc`, `mul_div_assoc'`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_one`, `pow_pos`, `smul_apply`, `smul_zero`, `sq_nonneg`, `sub_apply`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `two_ne_zero`, `two_smul`, `zero_add`, `zero_apply`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (40): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sqrt`, `ContDiff.sub`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `LinearIsometryEquiv.norm_map`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_le_sqrt`, `Real.sqrt_pos`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `dist_eq_norm`, `dist_zero_right`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `inner_zero_right`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.prod_mono`
- Mathlib.Order (21): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `eq_or_lt_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `max_lt`, `min_le_left`, `min_le_right`
- Mathlib.Topology (41): `Bornology.IsBounded.subset`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `ContinuousLinearMap.sub_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsLocalMax.isLocalMaxOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.continuous_iff`, `Metric.eventually_nhds_iff`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `isOpen_Ioo`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 454 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
