---
note: "Touching-By-C1-Function"
lean_digest: "sha256:4a2dc4a3334adc9734d82920b28d86264aa5a62af7221858312459fb7b06519b"
---

<!-- generated:start -->
# Proof of Touching a differentiable function by a C¹ function

The record of the Lean proof of [[Touching-By-C1-Function]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_above`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.exists_contDiff_one_touching_below`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (52): `abs_lt`, `abs_max_sub_max_le_abs`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_nonneg`, `add_zero`, `div_le_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_nonneg`, `le_abs_self`, `map_sub`, `map_zero`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_ne_zero`, `smul_apply`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_apply`, `sub_div`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_ne_zero`, `sub_nonneg`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le_two`, `zero_pow`
- Mathlib.Analysis (50): `Asymptotics.isLittleO_iff`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.neg`, `ContDiff.sub`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.image_sub_le_mul_sub_of_deriv_le`, `Convex.mul_sub_le_image_sub_of_le_deriv`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.neg`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasStrictDerivAt.hasDerivAt`, `HasStrictFDerivAt.hasFDerivAt`, `Real.hasDerivAt_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_sq`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_fderiv`, `continuous_norm`, `convex_Icc`, `dist_eq_norm`, `dist_zero_right`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_iff_isLittleO_nhds_zero`, `hasStrictFDerivAt_norm_sq`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.image_congr`, `Set.image_mono`, `Set.image_singleton`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (1): `Continuous.integral_hasStrictDerivAt`
- Mathlib.Order (30): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `csSup_le`, `csSup_le_csSup`, `csSup_singleton`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_le`, `max_le_max_right`, `max_lt`, `max_self`, `min_le_left`, `min_le_right`, `sup_of_le_left`
- Mathlib.Topology (41): `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.add`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.div`, `ContinuousAt.eq_1`, `ContinuousAt.inv₀`, `ContinuousAt.smul`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `IsCompact.bddAbove`, `IsCompact.image`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.closedBall_subset_closedBall`, `Metric.closedBall_zero`, `Metric.continuous_iff`, `Metric.mem_closedBall_self`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `continuousAt_const`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_self`, `eventually_nhdsWithin_of_forall`, `interior_subset`, `isOpen_ne`, `squeeze_zero`

The proof also uses 430 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
