---
note: "Vanishing-Discount-Selection"
lean_digest: "sha256:ab3a88dcb45dce7e3921c16cdf34c3153e07d4f7ac13ecf25953890bcdb7bc23"
---

<!-- generated:start -->
# Proof of Selection for the vanishing discount: the whole family of discounted solutions converges

The record of the Lean proof of [[Vanishing-Discount-Selection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_tendstoUniformly_discounted_add_effective`, in `PDEBase.HamiltonJacobi.VanishingDiscountSelection`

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
- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Periodic-Cost-Hamiltonian]]
- [[Evaluation-Cones]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]
- [[Periodic-Lipschitz-Subsolutions]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Characterization]]
- [[Discounted-Approximation-Rate]]
- [[Discounted-Cell-Solution-Characterization]]
- [[Vanishing-Discount-Limit-Characterization]]
- [[Subgradient-At-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Int.ceil_lt_add_one`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_le`, `abs_lt`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_sub_comm`, `add_pos'`, `add_sub_cancel_left`, `add_sub_sub_cancel`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `le_abs_self`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `zero_add`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (32): `Continuous.inner`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LipschitzWith.neg`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `inner_add_left`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_right`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`
- Mathlib.Data (12): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_congr`, `Set.mem_compl_iff`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (33): `Filter.Eventually.frequently`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `csSup_le`, `le_antisymm`, `le_ciInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `subset_rfl`, `sup_of_le_left`
- Mathlib.Topology (50): `Bornology.isBounded_def`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Ioo_mem_nhdsGT`, `IsCompact.bddAbove`, `IsCompact.continuous_sSup`, `IsCompact.exists_isMaxOn`, `IsCompact.image`, `IsCompact.image_of_continuousOn`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.dist_le_mul`, `Metric.eventually_nhds_iff`, `Metric.isBounded_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall_self`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `TendstoUniformly.continuous`, `UniformContinuousOn.continuousOn`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_add_right`, `dist_comm`, `dist_self`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 466 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
