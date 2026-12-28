---
note: "Frechet-Differentials-Touching"
lean_digest: "sha256:40a1dd7792a631547953a8b6c809d082b30c249fdd990a5bbc38f56563772feb"
---

<!-- generated:start -->
# Proof of Fréchet differentials as touching by C¹ functions

The record of the Lean proof of [[Frechet-Differentials-Touching]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiff_isLocalMax`, in `PDEBase.HamiltonJacobi.FrechetTouching`
- `PDEBase.HamiltonJacobi.mem_frechetSuperdiff_iff_exists_contDiffOn_isLocalMax`, in `PDEBase.HamiltonJacobi.FrechetTouching`
- `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiff_isLocalMin`, in `PDEBase.HamiltonJacobi.FrechetTouching`
- `PDEBase.HamiltonJacobi.mem_frechetSubdiff_iff_exists_contDiffOn_isLocalMin`, in `PDEBase.HamiltonJacobi.FrechetTouching`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `abs_le`, `abs_lt`, `abs_max_sub_max_le_abs`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_comm`, `abs_zero`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `le_abs_self`, `map_neg`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_ne_zero`, `smul_apply`, `sub_apply`, `sub_div`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_apply`
- Mathlib.Analysis (62): `Asymptotics.isLittleO_iff`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.sub`, `ContDiffAt.differentiableAt`, `ContDiffBump.continuous`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.tsupport_eq`, `ContDiffOn.contDiffAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.image_sub_le_mul_sub_of_deriv_le`, `Convex.mul_sub_le_image_sub_of_le_deriv`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.fun_neg`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasStrictDerivAt.hasDerivAt`, `HasStrictFDerivAt.hasFDerivAt`, `InnerProductSpace.toDual_symm_apply`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_sq`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_fderiv`, `continuous_norm`, `convex_Icc`, `dist_eq_norm`, `dist_zero_right`, `ext_inner_right`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasStrictFDerivAt_norm_sq`, `inner_neg_left`, `inner_zero_left`, `inner_zero_right`, `mem_closedBall_zero_iff`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.image_congr`, `Set.image_mono`, `Set.image_singleton`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (1): `Continuous.integral_hasStrictDerivAt`
- Mathlib.Order (32): `Filter.EventuallyEq.symm`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `csSup_le`, `csSup_le_csSup`, `csSup_singleton`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_le`, `max_le_max_right`, `max_lt`, `max_self`, `min_le_left`, `min_le_right`, `sup_of_le_left`
- Mathlib.Topology (49): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.add`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eq_1`, `ContinuousAt.inv₀`, `ContinuousAt.mul`, `ContinuousAt.smul`, `ContinuousAt.sub`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.neg`, `Filter.Tendsto.abs`, `Filter.Tendsto.div`, `Filter.Tendsto.max`, `IsCompact.bddAbove`, `IsCompact.image`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closedBall_subset_closedBall`, `Metric.closedBall_zero`, `Metric.continuous_iff`, `Metric.isOpen_iff`, `Metric.mem_closedBall`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousAt_const`, `continuousAt_id`, `continuous_const`, `continuous_const_add`, `continuous_iff_continuousAt`, `continuous_sub_right`, `dist_self`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `isClosed_tsupport`, `isOpen_ne`, `squeeze_zero`

The proof also uses 451 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
