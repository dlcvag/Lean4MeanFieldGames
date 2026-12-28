---
note: "Hopf-Lax-Solves-Hamilton-Jacobi"
lean_digest: "sha256:9c0f820710cbb1e7e1178a9979cfd83e9297e2ac17a7bbcc0fcb1bce59ec7989"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula solves the Hamilton–Jacobi equation

The record of the Lean proof of [[Hopf-Lax-Solves-Hamilton-Jacobi]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_solves_hamiltonJacobi`, in `PDEBase.HamiltonJacobi.HopfLaxSolution`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Biconjugate]]
- [[Conjugate-Convex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_pos`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `map_add`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_neg`, `smul_smul`, `smul_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (26): `ConvexOn.continuousOn`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.apply_symm_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope'`, `inner_neg_right`, `inner_smul_right`, `inner_zero_right`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (15): `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_module`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (32): `Equiv.iSup_comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.inter_mem`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioi_inter_Iio`, `Set.self_notMem_Ioi`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_ciInf`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_not_gt`, `le_refl`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_le`
- Mathlib.Topology (29): `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.fun_const_smul`, `Continuous.fun_sub`, `Continuous.lowerSemicontinuous`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearMap.coprod_apply`, `ContinuousOn.mono`, `Iio_mem_nhds`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.mem_closedBall`, `Real.dist_eq`, `continuousOn_univ`, `continuous_add`, `continuous_coe_real_ereal`, `continuous_const`, `continuous_id'`, `dist_self`, `isOpen_univ`, `le_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`

The proof also uses 479 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
