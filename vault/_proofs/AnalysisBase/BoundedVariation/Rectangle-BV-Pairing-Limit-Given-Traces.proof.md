---
note: "Rectangle-BV-Pairing-Limit-Given-Traces"
lean_digest: "sha256:eaf99076dcdf4bed5a949db7d2b061c5c7c47bb12ca425177bc0bd7df151b1c8"
---

<!-- generated:start -->
# Proof of Limit of pairings with derivatives of zero-trace approximations, given a Gauss–Green formula

The record of the Lean proof of [[Rectangle-BV-Pairing-Limit-Given-Traces]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_t_of_zero_trace`, in `AnalysisBase.BoundedVariation.RectangleLimit`
- `AnalysisBase.BoundedVariation.tendsto_integral_mul_deriv_x_of_zero_trace`, in `AnalysisBase.BoundedVariation.RectangleLimit`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub`, `abs_sub_comm`, `abs_sub_le`, `add_eq_zero`, `add_le_add`, `add_nonneg`, `div_one`, `div_pos`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_zero`
- Mathlib.Analysis (11): `ContDiff.add`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.mul`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `enorm_ne_top`, `norm_nonneg`
- Mathlib.Basic (1): `ENNReal.toReal_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.prod_mono`
- Mathlib.MeasureTheory (31): `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.sub`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.restrict_eq_self_of_ae_mem`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.norm_integral_le_of_norm_le_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `measurableSet_Ioo`
- Mathlib.Order (21): `Disjoint.mono_left`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `disjoint_compl_left`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_trans`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (20): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousMap.dist_apply_le_dist`, `ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints`, `ContinuousOn.comp`, `ContinuousOn.domRestrict`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `IsCompact.prod`, `IsOpen.prod`, `Metric.mem_closure_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_id`, `continuous_fst`, `continuous_snd`, `continuous_subtype_val`, `isCompact_iff_compactSpace`, `isOpen_Ioo`

The proof also uses 386 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
