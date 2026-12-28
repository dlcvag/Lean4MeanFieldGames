---
note: "Periodic-Homogenization-Cauchy"
lean_digest: "sha256:1c5a3833fd7714a6573272f16cd0faee38b5483cb23fae1e71dfd09f5bbe26f6"
---

<!-- generated:start -->
# Proof of Periodic homogenization of the Cauchy problem

The record of the Lean proof of [[Periodic-Homogenization-Cauchy]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySolution_homogenization_limit`, in `PDEBase.HamiltonJacobi.PeriodicHomogenization`
- `PDEBase.HamiltonJacobi.effective_solution_unique`, in `PDEBase.HamiltonJacobi.PeriodicHomogenization`
- `PDEBase.HamiltonJacobi.homogenization_cauchy`, in `PDEBase.HamiltonJacobi.PeriodicHomogenization`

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
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Has-Gradient-At]]

## Theorems used in the proof

- [[Cell-Problem-Existence]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Properties]]
- [[Frechet-Differentials-Touching]]
- [[Static-Viscosity-Reflection]]
- [[Strict-Extrema-Stability-Space-Time]]
- [[Viscosity-Uniqueness-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (64): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Nat.le_ceil`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_of_pos`, `abs_zero`, `add_apply`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `div_lt_iff₀`, `div_one`, `div_pos`, `half_pos`, `inv_nonneg`, `inv_pos_of_pos`, `lt_div_iff₀`, `map_add`, `map_inv₀`, `map_neg`, `map_sub`, `map_zero`, `mul_div_assoc'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_add`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `nsmul_eq_mul`, `nsmul_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `pow_one`, `smul_apply`, `smul_neg`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_add_sub_cancel`, `sub_add_sub_cancel'`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_self`, `two_ne_zero`, `zero_add`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (58): `ContDiff.add`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.norm_sq`, `ContDiff.pow`, `ContDiff.sub`, `Continuous.clm_apply`, `Continuous.clm_comp`, `Continuous.norm`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.const_add`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.const_sub`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_eq`, `LipschitzWith.neg`, `PiLp.norm_apply_le`, `Real.le_norm_self`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_snd`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_neg`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_snd`, `hasGradientAt_iff_hasFDerivAt`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_fst_le`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_snd_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `tendsto_norm_cocompact_atTop`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `NNReal.coe_one`, `Real.le_coe_toNNReal`
- Mathlib.Data (10): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (33): `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Frequently.and_eventually`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.exists_seq_forall_of_frequently`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_left`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.tendsto_pow_atTop`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Ioi_self`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (93): `Bornology.IsBounded.subset`, `BoundedContinuousFunction.arzela_ascoli`, `BoundedContinuousFunction.dist_coe_le_dist`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.const_smul`, `Continuous.continuousOn`, `Continuous.exists_forall_le`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.comp_smulₛₗ`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.sub_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.continuousAt`, `ContinuousOn.neg`, `ContinuousOn.sub`, `Filter.Tendsto.abs`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.sub`, `Homeomorph.isClosedEmbedding`, `Icc_mem_nhds`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.continuousOn_iff`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformEquicontinuous`, `Metric.continuousAt_iff`, `Metric.continuous_iff`, `Metric.tendstoLocallyUniformlyOn_iff`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoUniformlyOn.mono`, `TendstoUniformlyOn.tendsto_at`, `Topology.IsClosedEmbedding.tendsto_cocompact`, `UniformContinuousOn.continuousOn`, `UniformEquicontinuous.equicontinuous`, `continuous_add`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_add_right`, `dist_comm`, `dist_neg_neg`, `dist_nonneg`, `dist_sub_right`, `eventually_nhdsWithin_iff`, `ge_of_tendsto`, `gt_mem_nhds`, `isCompact_iff_compactSpace`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto'`, `nhdsWithin_le_nhds`, `prod_mem_nhds`, `self_mem_nhdsWithin`, `subset_closure`, `tendstoLocallyUniformlyOn_iff_forall_isCompact`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_pi_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 567 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
