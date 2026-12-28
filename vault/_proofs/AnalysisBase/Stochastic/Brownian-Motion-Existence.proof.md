---
note: "Brownian-Motion-Existence"
lean_digest: "sha256:fc76627e4312f126c39210589ae10e0e7162bca21f99fce4927f3b61ca2cbcc2"
---

<!-- generated:start -->
# Proof of Existence of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_isBrownianReal`, in `AnalysisBase.Stochastic.BrownianExistence`
- `AnalysisBase.Stochastic.exists_isBrownianMotion`, in `AnalysisBase.Stochastic.BrownianExistence`
- `AnalysisBase.Stochastic.exists_isFilteredPreBrownianReal`, in `AnalysisBase.Stochastic.BrownianExistence`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Motion-Natural-Filtration]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (56): `Even.pow_abs`, `Even.pow_nonneg`, `Finset.sum_const`, `Finset.sum_le_sum`, `Nat.floor_add_one`, `Nat.floor_div_ofNat`, `Nat.floor_le`, `Nat.floor_le_floor`, `Nat.floor_lt`, `Nat.lt_floor_add_one`, `abs_lt`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_sub_comm`, `abs_zero`, `add_div`, `add_le_add`, `add_mul`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_pos`, `div_pow`, `even_two_mul`, `inv_mul_cancel₀`, `inv_pos_of_pos`, `inv_pow`, `le_div_iff₀`, `mul_assoc`, `mul_comm`, `mul_div_cancel_right₀`, `mul_div_mul_right`, `mul_le_mul'`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_one`, `mul_pow`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_lt_two`, `pow_le_pow_left₀`, `pow_mul`, `pow_pos`, `pow_succ`, `sq_nonneg`, `sub_div`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (5): `PiLp.continuous_toLp`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `summable_geometric_of_lt_one`, `tendsto_pow_atTop_atTop_of_one_lt`
- Mathlib.Basic (11): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_zero`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `NNReal.eq`, `NNReal.mk.congr_simp`
- Mathlib.Data (32): `Finset.card_range`, `Finset.coe_insert`, `Finset.coe_singleton`, `Finset.countable_toSet`, `Finset.map_subset_map`, `Finset.mem_map`, `Finset.mem_map_of_mem`, `Finset.mem_range`, `Finset.mem_subtype`, `Finset.subtype_map_of_mem`, `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_ofNat`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.Countable.union`, `Set.countable_range`, `Set.iInter_congr_Prop`, `Set.iUnion_congr_Prop`, `Set.mem_insert_iff`, `Set.mem_singleton_iff`, `Set.mem_union_right`, `Set.ofPred_exists`, `Set.ofPred_forall`, `Set.piecewise_eq_of_mem`, `Set.piecewise_eq_of_notMem`, `Set.subset_union_left`, `Set.subset_union_right`
- Mathlib.MeasureTheory (43): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `Finset.measurable_restrict`, `Finset.measurable_restrict₂`, `Measurable.abs`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.fun_sub`, `Measurable.of_eval`, `Measurable.piecewise`, `Measurable.stronglyMeasurable`, `MeasurableSet.iInter`, `MeasurableSet.iUnion`, `MeasureTheory.Integrable.congr`, `MeasureTheory.IsProjectiveLimit.unique`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff`, `MeasureTheory.Measure.map_id`, `MeasureTheory.Measure.map_map`, `MeasureTheory.MemLp.integrable_norm_pow'`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eventually_notMem`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_map`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measurable_uncurry_of_continuous_of_measurable`, `MeasureTheory.measurePreserving_eval`, `MeasureTheory.measure_biUnion_finset_le`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, `MeasureTheory.ofReal_measureReal`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.tendstoInMeasure_iff_dist`, `MeasureTheory.tendstoInMeasure_of_tendsto_ae`, `measurableSet_le`, `measurable_const`, `measurable_of_tendsto_metrizable`, `measurable_pi_apply`, `measurable_pi_iff`
- Mathlib.Order (26): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `Set.mem_iUnion`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `ne_top_of_le_ne_top`, `not_lt`
- Mathlib.Probability (16): `MeasureTheory.MeasurePreserving.hasLaw`, `ProbabilityTheory.BrownianReal.isProjectiveMeasureFamily_projectiveFamily`, `ProbabilityTheory.BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily`, `ProbabilityTheory.HasLaw.comp`, `ProbabilityTheory.HasLaw.congr`, `ProbabilityTheory.HasLaw.integrable_fun_comp`, `ProbabilityTheory.HasLaw.integral_comp`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.memLp`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.gaussianReal_map_const_mul`, `ProbabilityTheory.iIndepFun_pi`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.meas_ge_le_variance_div_sq`, `ProbabilityTheory.memLp_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`
- Mathlib.Topology (32): `Continuous.add`, `Continuous.comp`, `Continuous.fun_pow`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.tendsto_ofReal`, `ENNReal.tsum_le_tsum`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_const`, `Filter.limUnder.congr_simp`, `Metric.continuous_iff`, `NNReal.dist_eq`, `Real.dist_eq`, `Summable.mul_left`, `Summable.tendsto_atTop_zero`, `cauchySeq_of_dist_le_of_summable`, `cauchySeq_tendsto_of_complete`, `coe_nndist`, `continuous_const`, `continuous_id'`, `continuous_pi`, `dist_comm`, `dist_le_tsum_of_dist_le_of_tendsto₀`, `dist_triangle4`, `gt_mem_nhds`, `summable_nat_add_iff`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_limUnder`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_pi_nhds`, `tendsto_sum_nat_add`
- TauCeti.MeasureTheory (1): `TauCeti.Measure.exists_isProjectiveLimit_of_countable`

The proof also uses 549 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
