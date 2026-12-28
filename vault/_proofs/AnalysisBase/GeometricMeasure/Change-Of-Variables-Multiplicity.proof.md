---
note: "Change-Of-Variables-Multiplicity"
lean_digest: "sha256:1145a3440a2b89b5dff7e3ab13192883ce2d9e7ba83499dcbb3c46e79ca50538"
---

<!-- generated:start -->
# Proof of Change of variables for Lipschitz maps with multiplicity

The record of the Lean proof of [[Change-Of-Variables-Multiplicity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.lintegral_mul_normDet_eq_lintegral_tsum_preimage_singleton`, in `AnalysisBase.GeometricMeasure.AreaChangeOfVariables`
- `AnalysisBase.GeometricMeasure.integrable_and_integral_mul_normDet_eq_integral_tsum_preimage_singleton`, in `AnalysisBase.GeometricMeasure.AreaChangeOfVariables`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hausdorff-Measure-Zero-Is-Counting]]
- [[Lipschitz-Image-Multiplicity]]
- [[Area-Formula-Multiplicity]]
- [[Nonnegative-Function-Indicator-Series]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `map_sub`, `max_zero_sub_max_neg_zero_eq_self`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_one`, `nonpos_iff_eq_zero`, `one_pos`, `pow_nonneg`, `sub_mul`
- Mathlib.Analysis (9): `ContinuousLinearMap.le_opNorm`, `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`, `LinearMap.normDet_nonneg`, `Real.ofReal_le_enorm`, `dist_eq_norm`, `finrank_euclideanSpace`, `measurable_fderiv`, `norm_fderiv_le_of_lipschitz`, `norm_nonneg`
- Mathlib.Basic (14): `ENNReal.coe_lt_top`, `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pow`, `ENNReal.pow_lt_top`, `ENNReal.toReal_mul`, `ENNReal.toReal_ofReal`, `ENat.toENNReal_one`, `NNReal.coe_nonneg`, `Set.not_finite`
- Mathlib.Data (4): `Fintype.card_fin`, `Set.Finite.encard_eq_coe_toFinset_card`, `Set.Infinite.encard_eq`, `Set.encard_singleton`
- Mathlib.Geometry (2): `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, `MeasureTheory.Measure.euclideanHausdorffMeasure_zero`
- Mathlib.MeasureTheory (40): `AEMeasurable.ae_eq_mk`, `AEMeasurable.congr`, `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.measurable_mk`, `AEMeasurable.mul`, `AEMeasurable.tsum`, `Continuous.measurable`, `ENNReal.measurable_ofReal`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.indicator`, `Measurable.mul`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Measure.count_apply_finite`, `MeasureTheory.Measure.count_apply_infinite`, `MeasureTheory.NullMeasurableSet.of_null`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_lt_top'`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_toReal`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_eq_zero_iff'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const''`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_mono`, `Metric.measure_ball_pos`, `measurable_const`
- Mathlib.Order (7): `Filter.Eventually.mono`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `LT.lt.ne'`, `lt_of_le_of_lt`
- Mathlib.Topology (12): `ENNReal.summable_toReal`, `ENNReal.tsum_comm`, `ENNReal.tsum_mul_left`, `ENNReal.tsum_mul_right`, `ENNReal.tsum_set_one`, `ENNReal.tsum_toReal_eq`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Summable.sub`, `Summable.tsum_sub`, `tsum_congr`, `tsum_subtype`
- TauCeti.Analysis (1): `ContinuousLinearMap.continuous_normDet`
- TauCeti.MeasureTheory (1): `LipschitzOnWith.euclideanHausdorffMeasure_image_le`

The proof also uses 253 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
