---
note: "Heat-Cauchy-Maximum-Principle"
lean_digest: "sha256:5413ec2eed736fe273328320228bade22c8b602beba15e80b0a6697a4c3377ed"
---

<!-- generated:start -->
# Proof of Maximum principle for the Cauchy problem of the heat equation

The record of the Lean proof of [[Heat-Cauchy-Maximum-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.heat_cauchy_maximum_principle`, in `PDEBase.Parabolic.HeatCauchyMaximum`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Parabolic-Weak-Maximum-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (69): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `Finset.sum_sub_distrib`, `Nat.lt_floor_add_one`, `Real.ringHom_apply`, `Real.sSup_of_not_bddAbove`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `add_apply`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `div_lt_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `four_ne_zero`, `ite_mul`, `le_of_forall_pos_le_add`, `lt_add_one`, `lt_div_iff₀`, `map_sub`, `mul_assoc`, `mul_div_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_ne_zero`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_mul_neg`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `one_pow`, `one_zsmul`, `pow_le_pow_left₀`, `pow_ne_zero`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sq`, `sq_abs`, `sq_nonneg`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `two_ne_zero`, `zero_add`, `zero_le`, `zero_lt_one`
- Mathlib.Analysis (98): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.norm_sq`, `ContDiff.sub`, `ContDiffAt.comp`, `ContDiffAt.contDiffWithinAt`, `ContDiffAt.continuousAt`, `ContDiffAt.differentiableAt`, `ContDiffAt.div`, `ContDiffAt.exp`, `ContDiffAt.fderiv_right`, `ContDiffAt.mul`, `ContDiffAt.norm_sq`, `ContDiffAt.prodMk`, `ContDiffAt.rpow`, `ContDiffAt.sub`, `ContDiffOn.comp`, `ContDiffOn.differentiableOn`, `ContDiffOn.mul`, `ContDiffOn.sub`, `ContinuousAt.inner`, `ContinuousAt.norm`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.const_mul`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.const_mul`, `DifferentiableWithinAt.hasDerivWithinAt`, `EuclideanSpace.inner_single_right`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.div`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.mul`, `HasDerivAt.mul_const`, `HasDerivWithinAt.comp`, `HasDerivWithinAt.const_add`, `HasDerivWithinAt.derivWithin`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasDerivAt`, `HasFDerivAt.norm_sq`, `HasFDerivAt.rpow_const`, `HasFDerivAt.smul`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `PiLp.norm_single`, `PiLp.single_eq_same`, `Real.add_one_le_exp`, `Real.contDiff_exp`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_nonneg`, `Real.exp_pos`, `Real.hasDerivAt_exp`, `Real.norm_eq_abs`, `Real.one_le_exp`, `Real.rpow_le_rpow_of_nonpos`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.rpow_sub_one`, `Real.sq_sqrt`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `contDiffAt_const`, `contDiffAt_fst`, `contDiffAt_id`, `contDiffAt_snd`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `derivWithin_const_mul`, `derivWithin_fun_sub`, `derivWithin_of_mem_nhds`, `dist_eq_norm`, `fderiv_const_mul`, `fderiv_fun_sub`, `frontier_ball`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivWithinAt_id`, `hasFDerivAt_id`, `inner_self_eq_norm_sq_to_K`, `inner_sub_left`, `norm_add_le`, `norm_nonneg`, `uniqueDiffOn_Ioc`
- Mathlib.Data (14): `Finset.mem_univ`, `Fintype.card_fin`, `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.mem_singleton_iff`, `Set.prod_mono`, `Set.range_nonempty`, `Set.subset_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (19): `Filter.Tendsto.congr'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Icc_self`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `csSup_le`, `le_antisymm`, `le_csSup`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (42): `Continuous.add`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousAt.add`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.div`, `ContinuousAt.mul`, `ContinuousAt.pow`, `ContinuousAt.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.smulRight.congr_simp`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `ContinuousWithinAt.mono`, `Ioc_mem_nhds`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `Metric.mem_sphere`, `closure_Ioc`, `closure_Ioo`, `closure_prod_eq`, `continuousAt_const`, `continuousAt_fst`, `continuousAt_snd`, `continuousOn_const`, `continuousOn_finsetSum`, `continuousOn_id`, `continuous_const`, `continuous_fst`, `continuous_snd`, `eventually_nhdsWithin_of_forall`, `mem_closure_iff_nhdsWithin_neBot`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 591 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
