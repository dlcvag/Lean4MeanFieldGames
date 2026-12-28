---
note: "Brownian-Variation-Integral"
lean_digest: "sha256:5009227807c788b1151401878e2762516f2d64eb8782f943e9829e41b5c27df5"
---

<!-- generated:start -->
# Proof of (dB)² = dt with its limit: weighted squared Brownian increments tend to the integral of the weight

The record of the Lean proof of [[Brownian-Variation-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_deriv_deriv_mul_sq_inc_sub_integral`, in `AnalysisBase.Stochastic.BrownianVariationIntegral`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Variation-Mesh]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (41): `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_range_sub`, `Finset.sum_range_succ`, `Finset.sum_sub_distrib`, `Right.add_pos_of_nonneg_of_pos`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_pow`, `abs_sub`, `abs_sub_comm`, `add_le_add`, `add_zero`, `div_mul_cancel₀`, `div_pos`, `le_abs_self`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_pos`, `neg_neg_of_pos`, `nonpos_iff_eq_zero`, `one_le_two`, `one_ne_zero`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq_abs`, `sub_le_sub_right`, `sub_mul`, `sub_nonneg`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_le`, `zero_pow`
- Mathlib.Analysis (23): `ContDiffOn.clm_apply`, `ContDiffOn.continuousOn_fderivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderivWithin`, `ContinuousOn.clm_apply`, `DifferentiableWithinAt.hasFDerivWithinAt`, `Filter.Tendsto.rpow_const`, `HasDerivAt.deriv`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasFDerivWithinAt.comp_hasDerivWithinAt`, `IsCompact.exists_bound_of_continuousOn`, `Real.norm_eq_abs`, `Real.rpow_two`, `Real.zero_rpow`, `UniqueDiffOn.prod`, `contDiffOn_const`, `hasDerivAt_const`, `hasDerivAt_id'`, `hasDerivWithinAt_univ`, `norm_mul`, `uniqueDiffOn_Ici`, `uniqueDiffOn_univ`
- Mathlib.Basic (10): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `NNReal.coe_sub`, `NNReal.image_coe_Icc`, `Real.coe_toNNReal`, `Real.toNNReal_pos`
- Mathlib.Data (6): `Finset.le_sup`, `Finset.mem_range`, `Nat.cast_one`, `Nat.cast_zero`, `Set.image_singleton`, `Set.mem_univ`
- Mathlib.MeasureTheory (53): `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `Finset.measurable_sum`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.of_uncurry_right`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.restrict_apply_le`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_union_add_inter`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.StronglyMeasurable.integral_prod_left`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum_measure`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_mono`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.norm_integral_le_of_norm_le_const`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_Icc`, `Real.volume_singleton`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_coe_nnreal_real`, `measurable_fst`, `measure_Icc_lt_top`
- Mathlib.Order (22): `Eq.le`, `Filter.Eventually.mono`, `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_inter_Icc_eq_singleton`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_union_Icc_eq_Icc`, `Set.mem_Ici`, `le_max_right`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_eq_left`, `sup_of_le_left`
- Mathlib.Probability (3): `MeasureTheory.Filtration.le`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (25): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.prodMk_right`, `Continuous.snd`, `Continuous.sup`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.pow`, `Filter.Tendsto.sub_const`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff_le`, `NNReal.continuous_coe`, `NNReal.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_order`

The proof also uses 415 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
