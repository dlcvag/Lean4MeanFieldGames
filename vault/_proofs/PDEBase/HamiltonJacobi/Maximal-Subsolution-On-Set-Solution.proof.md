---
note: "Maximal-Subsolution-On-Set-Solution"
lean_digest: "sha256:e7628d0209d2d34e1f7fb4c070cc95240a70b13e63bbe7448a6fcf6c73fa3656"
---

<!-- generated:start -->
# Proof of The maximal subsolution nonpositive on a closed set is a solution off the set

The record of the Lean proof of [[Maximal-Subsolution-On-Set-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.maximalSubsolutionOn_isStaticViscositySolution`, in `PDEBase.HamiltonJacobi.MaximalSubsolutionFormulas`

## Prerequisites

### Used in the statement

- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Mathlib-Convex-On]]
- [[Static-Viscosity-Subsolution]]
- [[Maximal-Subsolution-On-Set]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (62): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_max_sub_max_le_max`, `abs_of_nonneg`, `abs_of_pos`, `add_apply`, `add_pos'`, `add_sub_cancel`, `add_zero`, `conj_trivial`, `div_eq_mul_inv`, `div_le_div_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `half_lt_self`, `half_pos`, `lt_div_iff₀`, `map_sub`, `mul_comm`, `mul_div_assoc`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_mul_neg`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_le_one₀`, `pow_pos`, `pow_succ`, `pow_zero`, `smul_apply`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_mul`, `two_ne_zero`, `zero_add`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (49): `Asymptotics.IsLittleO.def`, `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.locallyLipschitz`, `Continuous.norm`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.sub`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub_const`, `HasGradientAtFilter.eq_1`, `LinearIsometryEquiv.continuous`, `Real.continuous_sqrt`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_iff`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `contDiff_const`, `dist_eq_norm`, `fderiv_add_const`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_inv`, `hasFDerivAt_id`, `hasGradientAt_iff_isLittleO_nhds_zero`, `inner_smul_left`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (10): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.Nonempty.to_subtype`, `Set.Subset.antisymm`, `Set.ext`, `eq_intCast`, `eq_natCast`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (38): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.EventuallyEq.symm`, `Filter.Ici_mem_atTop`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_iff_exists_mem`, `Filter.eventually_of_mem`, `Filter.inter_mem`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_iUnion`, `ciInf_le`, `csSup_le`, `exists_lt_of_lt_csSup`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_eq_left`, `max_le`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (81): `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.continuousAt`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.div`, `Filter.Tendsto.pow`, `Filter.Tendsto.sub`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.exists_infDist_eq_dist`, `IsClosed.notMem_iff_infDist_pos`, `IsCompact.elim_directed_cover`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.of_dist_le_mul`, `LocallyLipschitz.locallyLipschitzOn`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.infDist_le_dist_of_mem`, `Metric.infDist_zero_of_mem`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuousOn_const`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_triangle`, `dist_triangle_right`, `eventually_nhdsWithin_iff`, `isCompact_sphere`, `isOpen_lt`, `isOpen_univ`, `le_of_tendsto'`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 585 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
