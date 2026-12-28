---
note: "BV-Rectangle-Trace-Order"
lean_digest: "sha256:596d907d41e1c2ddcbe476c8ff1abf65e37c345c04c321f681a8838aee9ba60e"
---

<!-- generated:start -->
# Proof of BV traces on a rectangle preserve inequalities near a side

The record of the Lean proof of [[BV-Rectangle-Trace-Order]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.rectangle_bv_traces_ge_of_ae_ge_near_sides`, in `AnalysisBase.BoundedVariation.RectangleTraceSlices`
- `AnalysisBase.BoundedVariation.rectangle_bv_traces_le_of_ae_le_near_sides`, in `AnalysisBase.BoundedVariation.RectangleTraceSlices`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[BV-Rectangle-Traces-Strip-Averages]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_eq_zero`, `add_zero`, `div_one`, `div_pos`, `le_abs_self`, `le_of_neg_le_neg`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_sub`, `neg_le_neg`, `neg_lt_neg`, `neg_mul`, `neg_neg`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_eq_mul`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_zero`
- Mathlib.Analysis (3): `ContDiff.continuous`, `IsCompact.exists_bound_of_continuousOn`, `enorm_ne_top`
- Mathlib.Basic (2): `ENNReal.ofReal_zero`, `ENNReal.zero_ne_top`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.mem_prod`, `Set.prod_mono`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.MeasureTheory (69): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_compact`, `IntervalIntegrable.abs`, `IntervalIntegrable.sub`, `IsOpen.measurableSet`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.compl`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_eq_self_of_ae_mem`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.integral_neg_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.VectorMeasure.variation_neg`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_eq`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_sub_le`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_add_measure`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `Real.volume_real_Ioo_of_le`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Icc_of_le`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_comp_neg`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `measure_Ioo_lt_top`
- Mathlib.Order (34): `Disjoint.mono_left`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioo_right`, `Set.mem_Ioo`, `bot_le`, `disjoint_compl_left`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_min_iff`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_le`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `subset_rfl`
- Mathlib.Topology (30): `Continuous.continuousOn`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.neg_apply`, `ContinuousLinearEquiv.prodComm_apply`, `ContinuousLinearMap.ext_ring`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ENNReal.continuousAt_toReal`, `ENNReal.continuous_ofReal`, `Filter.Tendsto.add`, `Ioo_mem_nhdsGT`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.prod`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_id`, `dist_nonneg`, `dist_self`, `isOpen_Ioo`, `le_of_tendsto_of_tendsto`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 432 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
