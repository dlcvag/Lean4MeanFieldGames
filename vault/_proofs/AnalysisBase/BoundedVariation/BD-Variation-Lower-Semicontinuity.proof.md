---
note: "BD-Variation-Lower-Semicontinuity"
lean_digest: "sha256:17eaed3ec06652e59f774ea5e45bb6781b0a4b3429e85f3b3cc08d84236cd2b3"
---

<!-- generated:start -->
# Proof of Lower semicontinuity of total deformation

The record of the Lean proof of [[BD-Variation-Lower-Semicontinuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.deformationVariation_lowerSemicontinuous`, in `AnalysisBase.BoundedVariation.DeformationBasic`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Finset.sum_congr`, `div_le_one`, `div_one`, `div_self`, `div_zero`, `mul_comm`, `mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_neg_of_pos`, `sub_mul`, `sub_self`, `sub_zero`, `zero_le`
- Mathlib.Analysis (11): `ContDiff.continuous_fderiv`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ENNReal.rpow_ne_top_of_nonneg`, `HasCompactSupport.fderiv_apply`, `PiLp.norm_apply_le`, `contDiff_infty`, `norm_mul`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (6): `ENNReal.mul_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.zero_lt_top`, `ENNReal.zero_ne_top`, `eq_or_ne`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (28): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integrable_comp`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.IntegrableOn.of_forall_sdiff_eq_zero`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono_set`, `MeasureTheory.ae_of_all`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.integral_sub`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_liminf`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `iSup_le`, `le_iSup`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (15): `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousAt.tendsto`, `ENNReal.Tendsto.mul_const`, `ENNReal.continuous_ofReal`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.liminf_eq`, `continuous_const`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `squeeze_zero'`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 290 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
