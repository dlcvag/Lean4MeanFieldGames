---
note: "BV-Rectangle-Derivatives-Weak-Convergence"
lean_digest: "sha256:298512fd2e88a894b5ae25d8317d32315040f2e354b1063b1f4027783bb2a25a"
---

<!-- generated:start -->
# Proof of Weak-star convergence of BV derivative measures on a rectangle

The record of the Lean proof of [[BV-Rectangle-Derivatives-Weak-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_tendsto`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[BV-Rectangle-Derivatives]]
- [[BV-Variation-Lower-Semicontinuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_halves`, `add_le_add`, `add_lt_add_of_lt_of_le`, `add_zero`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `le_abs_self`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_apply`
- Mathlib.Analysis (24): `Bornology.IsBounded.exists_norm_le`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiffBump.contDiff_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.normed_convolution_eq_right`, `ContDiffBump.rOut_pos`, `Continuous.clm_apply`, `ContinuousLinearMap.opENorm_lsmul_le`, `ContinuousLinearMap.opNorm_lsmul_le`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.convolution`, `HasCompactSupport.fderiv_apply`, `Real.enorm_eq_ofReal`, `Real.norm_eq_abs`, `dist_eq_norm`, `enorm_le_iff_norm_le`, `enorm_mul`, `enorm_zero`, `norm_add_le`, `norm_sub_le`, `norm_sub_rev`, `ofReal_norm`
- Mathlib.Basic (6): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_pos`, `ENNReal.one_lt_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`
- Mathlib.Data (8): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.mem_sdiff`, `Set.subset_inter`, `Set.univ_inter`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.MeasureTheory (53): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasurableSet.exists_isOpen_sdiff_lt`, `MeasurableSet.inter`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.enorm_integral_le_lintegral_enorm`, `MeasureTheory.VectorMeasure.enorm_measure_le_variation`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.integral_fun_sub`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_neg_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_sub`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.of_sdiff`, `MeasureTheory.VectorMeasure.of_union`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_add_measure`, `MeasureTheory.integrable_const`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.tendsto_integral_of_L1`, `MeasureTheory.volume_preserving_finTwoArrow`, `PiLp.volume_preserving_ofLp`
- Mathlib.Order (31): `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.Tendsto.eventually`, `Filter.liminf_le_of_frequently_le'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.disjoint_sdiff_left`, `Set.inter_union_sdiff`, `bot_le`, `disjoint_inf_sdiff`, `le_iSup`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_irrefl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (32): `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext_ring`, `ENNReal.Tendsto.const_mul`, `Filter.Tendsto.neg`, `HasCompactSupport.isCompact_range`, `HasCompactSupport.uniformContinuous_of_continuous`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.exists_thickening_subset_open`, `IsCompact.isBounded`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `IsOpen.preimage`, `IsOpen.prod`, `Metric.mem_ball_self`, `Metric.mem_closure_iff`, `Metric.mem_thickening_iff`, `Metric.tendsto_atTop`, `Metric.uniformContinuous_iff`, `closure_mono`, `continuous_const`, `dist_comm`, `dist_triangle`, `exists_isOpen_superset_and_isCompact_closure`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isOpen_Ioo`, `subset_closure`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 533 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
