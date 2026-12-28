---
note: "Hopf-Lax-Ae-Solution"
lean_digest: "sha256:fdf6777f525b3cc864809ae35c45182d3c1308764d3608b1a9d36c2cea28b098"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula as an almost-everywhere solution

The record of the Lean proof of [[Hopf-Lax-Ae-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_ae_solution`, in `PDEBase.HamiltonJacobi.HopfLaxSolution`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Hopf-Lax-Function]]
- [[Mathlib-Convex-On]]
- [[Superlinear-Growth]]

### Used only in the proof

- [[Notation]]
- [[Proper-Function]]

## Theorems used in the proof

- [[Conjugate-Convex]]
- [[Hopf-Lax-Solves-Hamilton-Jacobi]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_le`, `abs_zero`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_one`, `div_mul_cancel₀`, `div_one`, `div_pos`, `inv_nonneg`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_le_abs`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_smul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (20): `ConvexOn.continuousOn`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.differentiableAt`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.apply_symm_apply`, `LipschitzOnWith.ae_differentiableWithinAt_of_mem`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `convex_univ`, `dist_eq_norm`, `dist_zero_right`, `inner_smul_right`, `inner_zero_right`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (14): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.toReal_coe`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (29): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `iSup_le`, `le_antisymm`, `le_ciInf`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_total`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (20): `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousLinearMap.coprod_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.map_add`, `ContinuousLinearMap.map_smul`, `ContinuousOn.mono`, `Ici_mem_nhds`, `IsCompact.exists_isMaxOn`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.mem_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_univ`, `continuous_snd`, `dist_self`, `isOpen_univ`

The proof also uses 483 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
