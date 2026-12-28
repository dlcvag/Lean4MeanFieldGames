---
note: "Sobolev-Differentiability-Large-Exponent"
lean_digest: "sha256:ba3c70c787e9443b1928552aede552673369f22fd2303fd3d5113588ae7ca4ba"
---

<!-- generated:start -->
# Proof of Almost everywhere differentiability of Sobolev functions for $p>n$

The record of the Lean proof of [[Sobolev-Differentiability-Large-Exponent]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_continuous_ae_eq_hasFDerivAt_of_locally_w1p`, in `AnalysisBase.Sobolev.Differentiability`
- `AnalysisBase.Sobolev.w1p_ae_hasFDerivAt_preciseRepresentative`, in `AnalysisBase.Sobolev.Differentiability`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lebesgue-Besicovitch-Closed-Balls]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Mathlib.Meta.Positivity.div_nonneg_of_pos_of_nonneg`, `Pi.sub_apply`, `Set.indicator_of_mem`, `abs_neg`, `add_nonneg`, `add_sub_cancel`, `div_one`, `div_pos`, `inv_mul_lt_iff₀`, `inv_nonneg`, `inv_zero`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_pos`, `smul_eq_mul`, `smul_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `zero_le`, `zero_sub`
- Mathlib.Analysis (34): `Asymptotics.isLittleO_iff`, `Continuous.norm`, `Continuous.rpow_const`, `ContinuousAt.inner`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.toReal_rpow`, `HasFDerivAt.congr_of_eventuallyEq`, `LinearIsometryEquiv.symm_apply_eq`, `NNReal.coe_rpow`, `NNReal.rpow_add_le_mul_rpow_add_rpow`, `Real.mul_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_sub`, `Real.zero_rpow`, `dist_eq_norm'`, `enorm_ne_top`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `hasFDerivAt_iff_isLittleO`, `inner_sub_right`, `inner_zero_right`, `norm_nonneg`, `norm_sub_le_norm_sub_add_norm_sub`, `norm_sub_rev`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (19): `ENNReal.coe_toNNReal_eq_toReal`, `ENNReal.div_le_iff`, `ENNReal.lt_add_right`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_div`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_lt_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_natCast`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `ENNReal.toReal_sub_of_le`
- Mathlib.Data (5): `Fintype.card_fin`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (45): `Bornology.IsBounded.measure_lt_top`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.addHaar_closedBall'`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono_set`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.locallyIntegrable_iff`, `MeasureTheory.measureReal_def`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.self_mem_ae_restrict`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setLIntegral_congr_fun`, `Metric.measure_closedBall_pos`, `measurableSet_closedBall`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (34): `Continuous.mul`, `Continuous.sub`, `ContinuousAt.congr`, `ContinuousAt.fun_sub`, `ContinuousOn.continuousAt`, `DenseRange.exists_mem_open`, `Filter.Tendsto.add_const`, `Filter.Tendsto.const_mul`, `Ioo_mem_nhdsGT`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `TopologicalSpace.Opens.isOpen`, `TopologicalSpace.countable_cover_nhds`, `TopologicalSpace.exists_dense_seq`, `continuousAt_const`, `continuousAt_id'`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `dist_comm`, `dist_pos`, `gt_mem_nhds`, `isOpen_Iio`, `mem_nhdsGT_iff_exists_Ioo_subset`, `nhdsWithin_eq_nhds`, `self_mem_nhdsWithin`, `tendsto_order`
- TauCeti.Analysis (14): `TauCeti.HasWeakFDerivOn.locallyIntegrableOn`, `TauCeti.W1p.ae_eq_preciseRepresentative`, `TauCeti.W1p.continuousOn_preciseRepresentative`, `TauCeti.W1p.exists_dist_preciseRepresentative_le`, `TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap`, `TauCeti.W1p.gradient_add_const`, `TauCeti.W1p.gradient_ofExponentLE_ae`, `TauCeti.W1p.gradient_restrictL_ae`, `TauCeti.W1p.gradient_sub`, `TauCeti.W1p.hasWeakFDerivOn`, `TauCeti.W1p.value_add_const_ae`, `TauCeti.W1p.value_ofExponentLE_ae`, `TauCeti.W1p.value_restrictL_ae`, `TauCeti.W1p.value_sub_ae`
- TauCeti.MeasureTheory (2): `TauCeti.MeasureTheory.preciseRepresentative_congr_ae_nhds`, `TauCeti.MeasureTheory.preciseRepresentative_eq_of_continuousAt`

The proof also uses 454 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
