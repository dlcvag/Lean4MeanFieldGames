---
note: "Elliptic-Weak-Maximum-Principle"
lean_digest: "sha256:74fb7d9269af8eff825f9cb8935260af259856b68c86c8ba711d853700256cd7"
---

<!-- generated:start -->
# Proof of Weak maximum principle for classical elliptic equations

The record of the Lean proof of [[Elliptic-Weak-Maximum-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.weak_maximum_principle`, in `PDEBase.Elliptic.WeakMaximumPrinciple`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (65): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `Finset.sum_ite_eq'`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_nonpos`, `FunLike.coe_sum`, `LE.le.isSelfAdjoint`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.single_apply`, `Real.sSup_neg`, `Right.add_pos_of_nonneg_of_pos`, `Set.mem_neg`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `add_apply`, `add_zero`, `div_mul_cancel₀`, `div_pos`, `even_two_mul`, `ite_mul`, `ite_pow`, `le_abs_self`, `le_of_forall_pos_le_add`, `map_sum`, `map_zero`, `mul_add`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_left_comm`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_nonneg`, `one_pow`, `one_smul`, `pow_ne_zero`, `pow_one`, `smul_apply`, `sq`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_apply`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (58): `CFC.sqrt_mul_sqrt_self`, `CFC.sqrt_nonneg`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `ContDiffOn.add`, `ContDiffOn.contDiffAt`, `ContDiffOn.mul`, `ContDiffOn.neg`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.continuousAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.clm_apply`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.add`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `HasFDerivAt.const_mul`, `HasFDerivAt.const_smul`, `HasFDerivAt.exp`, `HasFDerivAt.fderiv`, `HasFDerivAt.smul_const`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `Matrix.PosSemidef.nonneg`, `Matrix.instNonnegSpectrumClass`, `Matrix.instStarOrderedRing`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne'`, `PiLp.single_eq_same`, `Real.contDiff_exp`, `Real.continuous_exp`, `Real.exp_pos`, `Real.norm_eq_abs`, `WithLp.ofLp_sum`, `contDiffOn_const`, `dist_zero_right`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `isLocalMin_of_deriv_deriv_pos`, `norm_smul`
- Mathlib.Data (12): `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.Nonempty.mono`, `Set.Nonempty.ne_empty`, `Set.ext`, `Set.image_congr`, `Set.image_mono`, `Set.mem_image`, `Set.mem_image_of_mem`, `Set.mem_univ`, `Set.not_nonempty_iff_eq_empty`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Matrix.IsHermitian.apply`, `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`, `Matrix.ext`
- Mathlib.Order (24): `BddAbove.mono`, `Filter.Eventually.exists`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `IsGreatest.csSup_eq`, `IsLeast.csInf_eq`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `csSup_le`, `le_antisymm`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne'`, `lt_of_lt_of_le`, `lt_of_not_ge`, `not_le`
- Mathlib.Topology (39): `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset_closedBall`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.tendsto`, `ContinuousAt.const_mul`, `ContinuousAt.fun_pow`, `ContinuousAt.sub`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousWithinAt.tendsto`, `Filter.Eventually.self_of_nhds`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMaxOn`, `IsCompact.of_isClosed_subset`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `Metric.mem_closedBall`, `closure_minimal`, `continuousAt_id'`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `frontier_subset_closure`, `isClopen_iff`, `isClopen_iff_frontier_eq_empty`, `isClosed_Iic`, `isClosed_frontier`, `mem_closure_iff_nhdsWithin_neBot`, `mem_closure_of_tendsto`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `subset_closure`

The proof also uses 529 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
