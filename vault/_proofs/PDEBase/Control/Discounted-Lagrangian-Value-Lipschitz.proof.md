---
note: "Discounted-Lagrangian-Value-Lipschitz"
lean_digest: "sha256:4e32dc0dd93a17d3107457bd647a43ef69b38a7ef7dc69cfaf1565e83ba7756c"
---

<!-- generated:start -->
# Proof of The discounted Lagrangian value function is bounded and globally Lipschitz

The record of the Lean proof of [[Discounted-Lagrangian-Value-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_abs_le_discountedLagrangianValue`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.exists_lipschitzWith_discountedLagrangianValue`, in `PDEBase.Control.DiscountedLagrangianValue`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Discounted-Lagrangian-Value]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Discounted-Lagrangian-Value-Bounds]]
- [[Discounted-Lagrangian-Value-DPP]]
- [[Lagrangian-Inherited-Properties]]
- [[Legendre-Transform-Duality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_pos`, `add_nonneg`, `add_sub_cancel`, `inv_mul_cancel₀`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_le`, `neg_le_abs`, `neg_neg_of_pos`, `one_pos`, `one_smul`, `smul_smul`, `sub_ne_zero`, `sub_nonneg`, `sub_self`, `sub_zero`, `two_pos`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (20): `ConvexOn.continuousOn`, `IsCompact.exists_bound_of_continuousOn`, `Real.add_one_le_exp`, `Real.continuous_exp`, `Real.exp_le_one_iff`, `Real.exp_pos`, `Real.norm_eq_abs`, `dist_eq_norm`, `dist_zero_right`, `inner_zero_left`, `inner_zero_right`, `mem_ball_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.MeasureTheory (5): `Continuous.intervalIntegrable`, `IntervalIntegrable.congr`, `intervalIntegrable_const`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`
- Mathlib.Order (18): `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`
- Mathlib.Topology (23): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `IsCompact.exists_isMaxOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.of_dist_le_mul`, `Metric.isOpen_ball`, `Real.dist_eq`, `UniformContinuousOn.continuousOn`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_self`, `isOpen_univ`

The proof also uses 323 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
