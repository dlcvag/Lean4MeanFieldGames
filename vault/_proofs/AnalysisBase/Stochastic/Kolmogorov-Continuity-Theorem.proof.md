---
note: "Kolmogorov-Continuity-Theorem"
lean_digest: "sha256:43bd89d54d17a66679655c658fbdcb8059d901955869c8ed54e1c1b0c6211a50"
---

<!-- generated:start -->
# Proof of Kolmogorov's continuity theorem

The record of the Lean proof of [[Kolmogorov-Continuity-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_continuous_version_real`, in `AnalysisBase.Stochastic.KolmogorovContinuity`
- `AnalysisBase.Stochastic.exists_continuous_version`, in `AnalysisBase.Stochastic.KolmogorovContinuity`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (62): `Finset.sum_const`, `Finset.sum_le_sum`, `Nat.floor_add_one`, `Nat.floor_div_ofNat`, `Nat.floor_le`, `Nat.floor_le_floor`, `Nat.floor_lt`, `Nat.le_ceil`, `Nat.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `abs_lt`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `abs_zero`, `add_div`, `add_le_add`, `add_mul`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_one`, `inv_le_one_of_one_le₀`, `inv_lt_one_of_one_lt₀`, `inv_mul_cancel₀`, `inv_pos`, `inv_pos_of_pos`, `inv_pow`, `le_div_iff₀`, `le_self_add`, `mul_assoc`, `mul_comm`, `mul_div_cancel_right₀`, `mul_div_mul_right`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_le_pow₀`, `one_le_two`, `one_lt_two`, `one_mul`, `one_ne_zero`, `pow_mul`, `pow_pos`, `pow_succ`, `sub_div`, `sub_self`, `two_ne_zero`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (23): `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `PiLp.continuous_toLp`, `PiLp.enorm_apply_le`, `PiLp.ext`, `PiLp.sub_apply`, `Real.enorm_eq_ofReal_abs`, `Real.inv_rpow`, `Real.norm_eq_abs`, `Real.one_lt_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_ge`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.summable_nat_pow_inv`, `WithLp.measurable_ofLp`, `WithLp.measurable_toLp`, `summable_pow_mul_geometric_of_norm_lt_one`, `tendsto_pow_atTop_atTop_of_one_lt`
- Mathlib.Basic (11): `ENNReal.div_le_div`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`, `NNReal.coe_natCast`
- Mathlib.Data (18): `Finset.card_range`, `Finset.mem_range`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_ofNat`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Nat.mono_cast`, `Set.iInter_congr_Prop`, `Set.iUnion_congr_Prop`, `Set.ofPred_exists`, `Set.ofPred_forall`, `Set.piecewise_eq_of_mem`, `Set.piecewise_eq_of_notMem`
- Mathlib.MeasureTheory (25): `AEMeasurable.enorm`, `AEMeasurable.pow_const`, `Measurable.abs`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.fun_sub`, `Measurable.piecewise`, `Measurable.sub`, `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eventually_notMem`, `MeasureTheory.lintegral_mono`, `MeasureTheory.meas_ge_le_lintegral_div`, `MeasureTheory.measure_biUnion_finset_le`, `MeasureTheory.measure_mono`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.tendstoInMeasure_iff_dist`, `MeasureTheory.tendstoInMeasure_of_tendsto_ae`, `measurableSet_le`, `measurable_const`, `measurable_of_tendsto_metrizable`, `measurable_pi_apply`, `measurable_pi_iff`
- Mathlib.Order (28): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Topology (29): `Continuous.comp`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.tendsto_ofReal`, `ENNReal.tsum_le_tsum`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_const`, `Metric.continuous_iff`, `NNReal.dist_eq`, `Real.dist_eq`, `Summable.congr`, `Summable.mul_left`, `Summable.of_nonneg_of_le`, `Summable.tendsto_atTop_zero`, `cauchySeq_of_dist_le_of_summable`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_pi`, `dist_comm`, `dist_le_tsum_of_dist_le_of_tendsto₀`, `dist_triangle4`, `gt_mem_nhds`, `summable_nat_add_iff`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_limUnder`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_pi_nhds`, `tendsto_sum_nat_add`

The proof also uses 482 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
