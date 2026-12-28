---
note: "Cauchy-Existence-Uniqueness-No-Structure"
lean_digest: "sha256:f61a71c036a53da50c36eac54234a1bb19cba84d62c5b1eceaf5aab53cccf7a6"
---

<!-- generated:start -->
# Proof of The Cauchy problem without the Lipschitz structure condition

The record of the Lean proof of [[Cauchy-Existence-Uniqueness-No-Structure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cauchy_comparison_of_lipschitz_solutions`, in `PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`
- `PDEBase.HamiltonJacobi.cauchy_unique_of_lipschitz`, in `PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`
- `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_no_structure`, in `PDEBase.HamiltonJacobi.CauchyExistenceNoStructure`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Existence-Perron-Lipschitz]]
- [[Viscosity-Comparison-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_mul`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_le_add`, `add_lt_add`, `add_nonneg`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_eq_inv_mul`, `div_le_iff_of_neg`, `div_le_iff₀`, `div_one`, `div_pos`, `half_pos`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_sub`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_apply`, `smul_zero`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (31): `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.sub`, `ContinuousLinearMap.opNorm_le_bound`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.smul_const`, `HasDerivAt.tendsto_slope_zero_left`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `HasFDerivAt.sub`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `dist_eq_norm`, `hasDerivAt_id`, `hasFDerivAt_fst`, `hasFDerivAt_prodMk_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.prod_mono`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (24): `Filter.Eventually.filter_mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciInf_le`, `le_antisymm`, `le_ciInf`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (31): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.const_add`, `Continuous.fun_smul`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.sub_comp`, `ContinuousOn.continuousAt`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `Metric.closedBall_subset_ball`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `ge_of_tendsto`, `isOpen_univ`, `le_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_nhdsWithin_iff`

The proof also uses 418 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
