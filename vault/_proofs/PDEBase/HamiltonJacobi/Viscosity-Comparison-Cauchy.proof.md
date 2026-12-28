---
note: "Viscosity-Comparison-Cauchy"
lean_digest: "sha256:8150674e638ac97ff167f676e3f3d7442b9d4f473d7748a8d72d1b0bfc0a60f2"
---

<!-- generated:start -->
# Proof of Comparison principle for the Cauchy problem

The record of the Lean proof of [[Viscosity-Comparison-Cauchy]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscosity_comparison`, in `PDEBase.HamiltonJacobi.ViscosityUniqueness`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]
- [[Viscosity-Solution]]

## Theorems used in the proof

- [[Viscosity-Terminal-Time-Extrema]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (59): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `OfNat.ofNat_ne_zero`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_of_pos`, `add_apply`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_lt_iff₀'`, `div_pos`, `even_two_mul`, `inv_mul_le_iff₀`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_div_iff₀`, `map_add`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_apply`, `neg_eq_zero`, `neg_smul`, `one_div`, `one_pos`, `pow_one`, `pow_pos`, `smul_add`, `smul_apply`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `two_smul`, `zero_add`, `zero_apply`, `zero_pow`
- Mathlib.Analysis (40): `ContDiff.add`, `ContDiff.comp`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `Continuous.norm`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_le_iff`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_one`, `Real.sqrt_pos_of_pos`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `dist_eq_norm`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `innerSL_apply_norm`, `inner_zero_right`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.Order (20): `Filter.eventually_of_mem`, `LE.le.trans`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_le`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (31): `Bornology.IsBounded.subset_closedBall`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `ContinuousLinearMap.sub_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.prod`, `Metric.continuous_iff`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuous_add`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `self_mem_nhdsWithin`

The proof also uses 416 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
