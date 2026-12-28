---
note: "BV-Strict-Convergence-Weak-Derivatives"
lean_digest: "sha256:653378e53fdd18b6a1505977312300b038aa258e59252447fc93b3b3363091be"
---

<!-- generated:start -->
# Proof of Weak convergence of derivatives under strict BV convergence

The record of the Lean proof of [[BV-Strict-Convergence-Weak-Derivatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.strict_convergence_weak_derivatives`, in `AnalysisBase.BoundedVariation.WeakApproximation`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BV-Derivative]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[BV-Derivative-Uniqueness-And-Mass]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_nonneg`, `add_le_add`, `add_le_add_left`, `add_le_add_right`, `add_lt_add_of_lt_of_le`, `add_pos_of_nonneg_of_pos`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `le_abs_self`, `le_add_of_nonneg_right`, `lt_add_one`, `mul_comm`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_mul`, `sub_nonneg`, `sub_self`, `sum_apply`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (33): `Bornology.IsBounded.exists_norm_le`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.smul`, `ContDiffBump.contDiff_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.convolution`, `HasCompactSupport.fderiv_apply`, `PiLp.ext`, `PiLp.proj_apply`, `Real.norm_eq_abs`, `contDiff_const`, `dist_eq_norm`, `enorm_le_iff_norm_le`, `enorm_mul`, `enorm_zero`, `fderiv_fun_const`, `fderiv_of_notMem_tsupport`, `norm_add_le`, `norm_innerSL_le`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `ofReal_norm`, `toReal_enorm`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (11): `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.toReal_add`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`
- Mathlib.Data (9): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_image_of_mem`, `Set.mem_range_self`, `Set.subset_inter`, `Set.subset_univ`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (38): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.enorm_integral_le_lintegral_enorm`, `MeasureTheory.VectorMeasure.integral_add`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.integral_sub`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.ae_iff`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_union`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.tendsto_integral_of_L1`
- Mathlib.Order (26): `Filter.Eventually.and`, `Filter.Eventually.exists_forall_of_atTop`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.compl_inter_self`, `Set.sdiff_subset_sdiff_right`, `Set.union_sdiff_cancel`, `disjoint_sdiff_self_right`, `iSup_le`, `le_iSup`, `le_max_left`, `le_max_right`, `le_rfl`, `lt_max_of_lt_right`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (37): `Continuous.comp`, `Continuous.smul`, `Continuous.sub`, `ContinuousLinearMap.ext`, `ENNReal.Tendsto.const_mul`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.neg`, `HasCompactSupport.comp_left`, `HasCompactSupport.isCompact`, `HasCompactSupport.isCompact_range`, `HasCompactSupport.smul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `HasCompactSupport.zero`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `Metric.ball_mem_nhds`, `Metric.tendsto_atTop`, `Metric.uniformContinuous_iff`, `continuous_const`, `continuous_finsetSum`, `exists_isOpen_superset_and_isCompact_closure`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `lt_mem_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_comp_subset`, `tsupport_smul_subset_left`, `tsupport_zero`

The proof also uses 506 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
