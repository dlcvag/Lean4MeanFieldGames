---
note: "Periodic-Viscosity-Comparison-Lipschitz-Subsolution"
lean_digest: "sha256:0a8239d49b2ea9eeedf6e247f69d66c49aae61abe4c512147763aaf80f6e682e"
---

<!-- generated:start -->
# Proof of Comparison for periodic viscosity solutions with a Lipschitz subsolution

The record of the Lean proof of [[Periodic-Viscosity-Comparison-Lipschitz-Subsolution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.periodic_viscosity_le_of_lip_left`, in `PDEBase.HamiltonJacobi.PeriodicComparisonLipschitz`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]
- [[Viscosity-Solution]]

## Theorems used in the proof

- [[Viscosity-Smooth-Test-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (88): `Even.pow_nonneg`, `Finset.sum_const`, `Finset.sum_le_sum`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_neg`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_lt_iff`, `add_apply`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_zero`, `div_le_div_iff₀`, `div_lt_iff₀`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `inv_mul_eq_div`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_div_iff₀`, `le_of_mul_le_mul_right`, `map_sub`, `mul_assoc`, `mul_div_assoc'`, `mul_div_cancel₀`, `mul_inv_rev`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_div_pos`, `one_mul`, `one_ne_zero`, `pow_le_pow_left₀`, `pow_ne_zero`, `pow_one`, `pow_pos`, `smul_add`, `smul_apply`, `smul_neg`, `smul_zero`, `sq`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_ne_zero_of_ne`, `sub_neg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `two_ne_zero`, `two_smul`, `zero_add`, `zero_apply`, `zero_div`, `zero_lt_one`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (62): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `ContDiffOn.add`, `ContDiffOn.div`, `ContDiffOn.sub`, `Continuous.clm_comp`, `Continuous.norm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_sub`, `HasDerivAt.div`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.ext`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos_of_pos`, `contDiffOn_const`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_snd`, `inner_zero_right`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (7): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.Subset.rfl`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (31): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Icc_subset_Icc_right`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_antisymm`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_max_of_lt_left`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`, `lt_of_not_ge`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`, `subset_rfl`
- Mathlib.Topology (37): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.prod_ext`, `ContinuousLinearMap.sub_comp`, `ContinuousOn.comp`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.continuousOn_iff`, `Metric.mem_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_le_nhds`

The proof also uses 544 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
