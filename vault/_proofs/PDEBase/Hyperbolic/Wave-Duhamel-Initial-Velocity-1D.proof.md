---
note: "Wave-Duhamel-Initial-Velocity-1D"
lean_digest: "sha256:04a6a2830e604d83777a9c75039a3faa96d1b4c2bcbf83a39bc0ed62ff4b7743"
---

<!-- generated:start -->
# Proof of Zero initial velocity for the 1D wave Duhamel formula

The record of the Lean proof of [[Wave-Duhamel-Initial-Velocity-1D]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveDuhamel_tendsto_deriv`, in `PDEBase.Hyperbolic.WaveDuhamel`

## Prerequisites

### Used in the statement

- [[Wave-Duhamel-Formula-1D]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_sub_abs_le_abs_sub`, `add_apply`, `add_halves`, `add_le_add`, `add_lt_add`, `add_zero`, `div_one`, `div_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_one`, `mul_pos`, `neg_le_abs`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_apply`, `smul_eq_mul`, `sub_eq_add_neg`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_sub`
- Mathlib.Analysis (47): `Asymptotics.isLittleO_iff`, `ContDiffOn.add`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.div_const`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `DifferentiableWithinAt.hasFDerivWithinAt`, `HasDerivAt.comp`, `HasDerivAt.comp_add_const`, `HasDerivAt.comp_sub_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.const_sub`, `HasDerivAt.deriv`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.div_const`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.sub`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `HasFDerivWithinAt.differentiableWithinAt`, `HasFDerivWithinAt.fderivWithin`, `HasStrictDerivAt.hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `Prod.norm_def`, `Real.norm_eq_abs`, `UniqueDiffOn.prod`, `contDiffOn_succ_iff_fderivWithin`, `contDiffOn_zero`, `convex_uIcc`, `dist_eq_norm`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivWithinAt_iff_isLittleO`, `hasDerivWithinAt_univ`, `hasFDerivWithinAt_iff_isLittleO`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `norm_add_le`, `norm_nonneg`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (20): `Continuous.integral_hasStrictDerivAt`, `Continuous.intervalIntegrable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.mul_const`, `IntervalIntegrable.sub`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Measure.restrict_mono`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mul_const`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_uIcc`
- Mathlib.Order (34): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Icc_right`, `Set.left_mem_uIcc`, `Set.mem_Ici`, `Set.right_mem_uIcc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`, `sup_of_le_left`, `sup_of_le_right`
- Mathlib.Topology (39): `Continuous.comp'`, `Continuous.comp_continuousOn`, `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.fun_sub`, `Continuous.prodMk`, `Continuous.snd`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.continuousWithinAt`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.smul`, `ContinuousOn.sub`, `ContinuousWithinAt.tendsto`, `Icc_mem_nhds`, `Ici_mem_nhds`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.ball_mem_nhds`, `Metric.continuousWithinAt_iff`, `Metric.mem_ball`, `Metric.mem_nhdsWithin_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_id`, `continuousOn_univ`, `continuous_add`, `continuous_const`, `continuous_id'`, `dist_self`, `eventually_nhdsWithin_iff`, `nhdsWithin_mono`, `self_mem_nhdsWithin`

The proof also uses 379 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
