---
note: "Convex-Local-Derivative-Average-Bound"
lean_digest: "sha256:d3a6f273a9cb1cb6c887638de9c30beea4d0fabef98a8d9a9ef42e231fb76f38"
---

<!-- generated:start -->
# Proof of Local Fréchet derivative bound for convex functions by $L^1$ averages

The record of the Lean proof of [[Convex-Local-Derivative-Average-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_const_norm_fderiv_le_average_of_convexOn`, in `AnalysisBase.Convex.ConvexGradientBound`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_nonneg`, `add_le_add`, `add_pos'`, `add_zero`, `div_le_div_of_nonneg_left`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_pow`, `inv_nonneg`, `le_abs_self`, `le_inv_mul_iff₀`, `le_of_mul_le_mul_right`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_abs_le`, `neg_eq_zero`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_le_pow_left₀`, `pow_pos`, `smul_add`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (10): `ConvexOn.continuousOn`, `HasFDerivAt.le_of_lipschitzOn`, `Real.norm_of_nonneg`, `Real.norm_two`, `dist_eq_norm`, `enorm_ne_top`, `finrank_euclideanSpace_fin`, `norm_add_le`, `norm_neg`, `norm_smul`
- Mathlib.Basic (2): `ENNReal.toReal_pos`, `Real.coe_toNNReal`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.MeasureTheory (19): `ContinuousOn.integrableOn_compact`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.Measure.addHaar_real_closedBall`, `MeasureTheory.ae_of_all`, `MeasureTheory.average_nonneg`, `MeasureTheory.exists_le_setAverage`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `Metric.measure_ball_pos`, `Metric.measure_closedBall_pos`, `measurableSet_closedBall`
- Mathlib.Order (12): `Eq.le`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `ne_of_gt`
- Mathlib.Topology (19): `Continuous.abs`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.sub`, `LipschitzOnWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.closedBall_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_pos`, `dist_self`, `dist_triangle`, `isOpen_univ`

The proof also uses 457 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
