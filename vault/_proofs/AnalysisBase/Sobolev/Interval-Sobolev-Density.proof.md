---
note: "Interval-Sobolev-Density"
lean_digest: "sha256:69cfef74a2f774b89fb04cd762a585ef454ee892736331a6b2122d86c7d9ae03"
---

<!-- generated:start -->
# Proof of Density of Smooth Functions in W^{1,p}(a, b)

The record of the Lean proof of [[Interval-Sobolev-Density]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_sobolev_density`, in `AnalysisBase.Sobolev.IntervalExtension`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Interval-Sobolev-Extension]]
- [[Young-Convolution-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Function.mem_support`, `Right.add_pos_of_nonneg_of_pos`, `Set.mem_add`, `abs_le`, `abs_lt`, `abs_of_nonneg`, `add_le_add`, `add_pos'`, `add_sub_cancel_right`, `div_lt_one`, `div_one`, `div_pos`, `half_lt_self`, `inv_one`, `inv_pos_of_pos`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_neg`, `mul_one`, `neg_div`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_lt_two`, `one_mul`, `one_ne_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`, `zero_le`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (42): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.le_one`, `ContDiffBump.nonneg'`, `ContDiffBump.nonneg_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_eq`, `ContDiffBump.support_normed_eq`, `DifferentiableAt.hasDerivAt`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolution`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.hasDerivAt_convolution_left`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.deriv`, `HasDerivAt.neg`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le`, `MeasureTheory.convolution_lsmul_swap`, `MeasureTheory.support_convolution_subset`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_id`, `cthickening_cthickening`, `dist_eq_norm`, `hasDerivAt_const`, `hasDerivAt_id`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (8): `ENNReal.ofReal_add`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`
- Mathlib.Data (3): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (23): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `Continuous.memLp_of_hasCompactSupport`, `IsCompact.measurableSet`, `IsCompact.measure_lt_top`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_le`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.eLpNorm_sub_le_of_dist_bdd`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `measurableSet_Ioo`
- Mathlib.Order (19): `Eq.trans_lt`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_eq`, `LT.lt.trans_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (27): `Continuous.continuousOn`, `Continuous.sub`, `ENNReal.tendsto_nhds_zero`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_right`, `HasCompactSupport.of_support_subset_isCompact`, `IsCompact.cthickening`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.ball_subset_closedBall`, `Metric.cthickening_closure`, `Metric.cthickening_mono`, `Metric.isClosed_cthickening`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_cthickening_of_dist_le`, `Metric.self_subset_cthickening`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `closure_minimal`, `dist_self`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_order`

The proof also uses 439 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
