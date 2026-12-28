---
note: "Kolmogorov-Riesz-Local"
lean_digest: "sha256:61abb27274286a76829ae73dba9255154a4d98b7254d61fc4a8db7cd3e45e265"
---

<!-- generated:start -->
# Proof of Local Kolmogorov–Riesz Compactness Theorem

The record of the Lean proof of [[Kolmogorov-Riesz-Local]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.kolmogorov_riesz_local`, in `AnalysisBase.Lp.KolmogorovRieszCorollaries`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]
- [[Uniform-Lp-Tails]]

## Theorems used in the proof

- [[Kolmogorov-Riesz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Pi.smul_apply`, `Pi.sub_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub`, `add_comm`, `add_halves`, `add_le_add`, `add_lt_add_of_le_of_lt`, `div_nonneg`, `div_one`, `div_pos`, `exists_nat_ge`, `half_pos`, `lt_add_one`, `mul_add`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul'`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `one_div_mul_cancel`, `one_div_nonneg`, `one_mul`, `one_ne_zero`, `one_pos`, `self_le_add_left`, `self_le_add_right`, `sub_nonneg`, `sub_self`, `two_mul`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (25): `ContDiffBump.continuous`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.nonneg'`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.rOut_pos`, `ContDiffBump.support_eq`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_le_rpow_of_exponent_le`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `Real.enorm_eq_ofReal_abs`, `Real.enorm_of_nonneg`, `Real.mul_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `dist_eq_norm`, `dist_self_add_left`, `dist_zero_right`, `enorm_mul`, `enorm_smul`, `isBounded_iff_forall_norm_le`
- Mathlib.Basic (13): `ENNReal.mul_le_mul_iff_right`, `ENNReal.mul_pos`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`
- Mathlib.Data (8): `Nat.cast_le`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.image`, `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_iUnion₂`, `Set.mem_sdiff`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (66): `Continuous.aestronglyMeasurable`, `Measurable.add`, `Measurable.add_const`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `MeasurableSet.compl`, `MeasurableSet.diff`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_mono_enorm`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_zero`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_add_left_eq_self`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.tendsto_measure_iInter_atTop`, `Metric.measure_ball_pos`, `measurableSet_ball`, `measurableSet_closedBall`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (27): `Filter.Eventually.exists`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iInter`, `Set.sdiff_subset`, `Set.sdiff_subset_sdiff_right`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_choice`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (17): `Continuous.add`, `Continuous.comp`, `Filter.Tendsto.eventually_lt_const`, `HasCompactSupport.uniformContinuous_of_continuous`, `IsClosed.isComplete`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.mem_ball`, `Metric.totallyBounded_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `TotallyBounded.closure`, `continuous_const`, `continuous_id`, `dist_triangle`, `isClosed_closure`, `isCompact_iff_totallyBounded_isComplete`

The proof also uses 418 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
