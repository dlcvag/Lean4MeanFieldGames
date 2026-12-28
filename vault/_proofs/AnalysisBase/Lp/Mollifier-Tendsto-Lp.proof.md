---
note: "Mollifier-Tendsto-Lp"
lean_digest: "sha256:d5dd065f705d295a16c43f51e89193e655ec2c280144a94c9a86c1b7dd00b4e2"
---

<!-- generated:start -->
# Proof of Convergence of mollifiers in $L^p(\mathbb{R}^d)$

The record of the Lean proof of [[Mollifier-Tendsto-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.mollifier_tendsto_lp`, in `AnalysisBase.Lp.Mollification`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_lt_div_of_pos_right`, `div_self`, `half_le_self`, `half_pos`, `mul_le_mul'`, `mul_one_div`, `one_div_nonneg`, `one_lt_two`, `one_mul`, `smul_eq_mul`, `sub_eq_add_neg`, `zero_lt_one`
- Mathlib.Analysis (15): `ContDiff.continuous`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_lsmul`, `Real.enorm_of_nonneg`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `norm_neg`
- Mathlib.Basic (9): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (46): `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.measurable`, `ENNReal.measurable_ofReal`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (18): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_refl`, `lt_min`, `min_le_left`, `min_le_right`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (18): `Continuous.add`, `Continuous.tendsto`, `ContinuousMap.continuous`, `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `IsCompact.of_isClosed_subset`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.closedBall_subset_ball`, `Metric.mem_nhds_iff`, `continuous_const`, `continuous_fst`, `continuous_snd`, `gt_mem_nhds`, `isClosed_tsupport`, `subset_closure`, `tendsto_const_nhds`

The proof also uses 310 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
