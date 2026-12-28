---
note: "Kolmogorov-Riesz"
lean_digest: "sha256:7f70345b5676e34d013890cb35bc02d28a985f058a405e1fc0ba659da2e6cc88"
---

<!-- generated:start -->
# Proof of The Kolmogorov--Riesz compactness theorem

The record of the Lean proof of [[Kolmogorov-Riesz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.totallyBounded_iff_kolmogorov_riesz`, in `AnalysisBase.Lp.KolmogorovRiesz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Uniform-Lp-Tails]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Finite-Family-Uniform-Lp-Tails]]
- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Int.floor_le`, `Int.floor_mono`, `Int.lt_floor_add_one`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_div`, `abs_le`, `abs_of_pos`, `abs_sub_comm`, `abs_sub_lt_iff`, `add_halves`, `add_le_add`, `add_lt_add`, `add_pos'`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_one`, `div_lt_iff₀`, `div_lt_one`, `div_pos`, `div_self`, `half_pos`, `inv_nonneg`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_sub`, `one_div_nonneg`, `one_mul`, `one_pos`, `pow_one`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (25): `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.opNNNorm_lsmul`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_lsmul`, `MeasureTheory.enorm_convolution_le`, `Real.enorm_eq_ofReal_abs`, `Real.enorm_of_nonneg`, `Real.rpow_nonneg`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `isBounded_iff_forall_norm_le`, `norm_neg`
- Mathlib.Basic (16): `ENNReal.HolderConjugate.inv_one_sub_inv'`, `ENNReal.add_lt_add_left`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `Set.Finite.to_subtype`, `Set.toFinite`
- Mathlib.Data (9): `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.exists_finset_coe`, `Set.Finite.image`, `Set.Finite.pi`, `Set.Finite.subset`, `Set.mem_iInter₂`, `Set.mem_iUnion₂`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (65): `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.measurable`, `Continuous.memLp_of_hasCompactSupport`, `ENNReal.measurable_ofReal`, `IsCompact.measure_lt_top`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.isometry_compMeasurePreserving`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_indicator_le`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_neg`, `MeasureTheory.eLpNorm_sub_le`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `measurableSet_closedBall`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.biInter_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.finite_Icc`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`
- Mathlib.Topology (16): `Continuous.add`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousMap.continuous`, `IsCompact.totallyBounded`, `Isometry.dist_eq`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `Metric.totallyBounded_iff`, `TotallyBounded.isBounded`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_comm`, `dist_triangle4`

The proof also uses 448 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
