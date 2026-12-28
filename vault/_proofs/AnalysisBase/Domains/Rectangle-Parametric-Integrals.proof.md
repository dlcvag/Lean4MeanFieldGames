---
note: "Rectangle-Parametric-Integrals"
lean_digest: "sha256:6136ccd595912a6fdc48236430f1b94bcab0a7b8a73794d44c25d4a265f1d0f2"
---

<!-- generated:start -->
# Proof of Regularity of partial primitives on a rectangle

The record of the Lean proof of [[Rectangle-Parametric-Integrals]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.rect_c1_integral_snd`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_c2_integral_snd`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_c1_integral_fst`, in `AnalysisBase.Domains.RectangleCalculus`
- `AnalysisBase.Domains.rect_c2_integral_fst`, in `AnalysisBase.Domains.RectangleCalculus`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Rectangle-C1-Partial-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `add_apply`, `add_halves`, `add_le_add`, `add_lt_add_of_le_of_lt`, `add_zero`, `div_one`, `div_pos`, `half_pos`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `zero_add`
- Mathlib.Analysis (32): `Asymptotics.isLittleO_iff`, `ContDiff.contDiffOn`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.continuousOn`, `ContDiffOn.differentiableOn`, `ContDiffOn.smul`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.differentiableWithinAt`, `ContinuousLinearEquiv.fderivWithin`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mul_const`, `HasDerivWithinAt.sub`, `HasDerivWithinAt.sub_const`, `HasFDerivWithinAt.differentiableWithinAt`, `HasFDerivWithinAt.fderivWithin`, `IsCompact.exists_bound_of_continuousOn`, `Prod.norm_def`, `Real.norm_eq_abs`, `contDiffOn_const`, `contDiffOn_succ_iff_fderivWithin`, `contDiffOn_zero`, `convex_uIcc`, `dist_eq_norm`, `fderivWithin_comp`, `hasDerivWithinAt_id`, `hasFDerivWithinAt_iff_isLittleO`, `norm_add_le`, `norm_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.EqOn.mono`
- Mathlib.MeasureTheory (11): `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.congr`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (24): `LE.le.trans`, `LT.lt.le`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.right_mem_uIcc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `Set.uIoc_subset_uIcc`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `max_eq_left`, `max_lt`, `min_le_left`, `min_le_right`, `ne_of_gt`, `sup_of_le_left`
- Mathlib.Topology (24): `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.smul`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousWithinAt_iff`, `Metric.eventually_nhds_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `dist_nonneg`, `dist_self`, `eventually_nhdsWithin_iff`

The proof also uses 372 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
