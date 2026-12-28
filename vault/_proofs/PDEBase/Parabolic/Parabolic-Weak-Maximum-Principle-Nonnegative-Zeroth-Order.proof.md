---
note: "Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order"
lean_digest: "sha256:1d60045fe77079786bae6ed19f4d134128c8451b9b10838ec803096c67a3d2f8"
---

<!-- generated:start -->
# Proof of Parabolic weak maximum principle with nonnegative zeroth-order coefficient

The record of the Lean proof of [[Parabolic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.weak_maximum_principle_nonneg_zeroth_order`, in `PDEBase.Parabolic.WeakMaximumPrinciple`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_nonpos`, `FunLike.coe_sum`, `LE.le.isSelfAdjoint`, `Pi.single_apply`, `add_pos'`, `add_zero`, `div_nonneg_of_nonpos`, `div_one`, `div_pos`, `even_two_mul`, `map_sum`, `map_zero`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_left_comm`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_ne_zero`, `pow_one`, `smul_apply`, `sq_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_apply`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (43): `CFC.sqrt_mul_sqrt_self`, `CFC.sqrt_nonneg`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `ContDiffOn.differentiableOn`, `ContDiffOn.neg`, `DifferentiableAt.continuousAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.clm_apply`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr_deriv`, `HasDerivWithinAt.const_mul`, `HasDerivWithinAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt_of_eq`, `IsLocalMax.deriv_eq_zero`, `IsLocalMax.fderiv_eq_zero`, `Matrix.PosSemidef.nonneg`, `Matrix.instNonnegSpectrumClass`, `Matrix.instStarOrderedRing`, `PiLp.ext`, `WithLp.ofLp_sum`, `derivWithin.fun_neg`, `fderiv_fun_neg`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasDerivWithinAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `isLocalMin_of_deriv_deriv_pos`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.image`, `Set.Nonempty.mono`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `Matrix.IsHermitian.apply`, `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`, `Matrix.ext`, `slope_def_field`
- Mathlib.Order (25): `Eq.subset`, `Filter.Eventually.exists`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_of_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.left_mem_Icc`, `csSup_le`, `eq_or_lt_of_le`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_of_le_of_ne'`, `lt_of_not_ge`, `ne_of_gt`, `ne_of_lt`, `not_le`, `not_le_of_gt`
- Mathlib.Topology (40): `Bornology.IsBounded.isCompact_closure`, `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fun_smul`, `Continuous.tendsto`, `ContinuousAt.const_mul`, `ContinuousAt.fun_pow`, `ContinuousAt.sub`, `ContinuousLinearMap.ext`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.sub`, `ContinuousOn.sup`, `Filter.Eventually.self_of_nhds`, `Ioi_mem_nhds`, `IsCompact.bddAbove`, `IsCompact.exists_isMaxOn`, `IsCompact.image_of_continuousOn`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.union`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `closure_Ioc`, `closure_prod_eq`, `continuousAt_id'`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `continuous_snd`, `frontier_subset_closure`, `ge_of_tendsto`, `inter_mem_nhdsWithin`, `isClosed_frontier`, `isCompact_singleton`, `nhdsWithin_le_iff`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `subset_closure`

The proof also uses 514 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
