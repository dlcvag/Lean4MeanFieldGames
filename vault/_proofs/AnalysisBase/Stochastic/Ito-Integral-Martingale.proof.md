---
note: "Ito-Integral-Martingale"
lean_digest: "sha256:8b6a29c87b6720d02c644731cb2cfafa737c1191e37eef160a18326423cb6c88"
---

<!-- generated:start -->
# Proof of The Itô integral is a martingale, with a maximal inequality

The record of the Lean proof of [[Ito-Integral-Martingale]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.martingale_itoIntegral`, in `AnalysisBase.Stochastic.ItoContinuousVersion`
- `AnalysisBase.Stochastic.measure_sup_itoIntegral_le`, in `AnalysisBase.Stochastic.ItoContinuousVersion`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Ito-Class]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Elementary-Processes]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Integral]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]
- [[Ito-Isometry]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (55): `CharP.cast_eq_zero`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.floor_le`, `Nat.floor_le_of_le`, `Nat.lt_floor_add_one`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply`, `Set.indicator_mul_left`, `abs_lt`, `abs_nonneg`, `add_div`, `add_zero`, `div_eq_mul_one_div`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one_of_le₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `eq_zero_or_pos`, `exists_pow_lt_of_lt_one`, `le_div_iff₀`, `lt_div_iff₀`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_cancel_right₀`, `mul_div_mul_right`, `mul_le_mul'`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `one_div`, `one_div_pow`, `one_le_two`, `one_mul`, `pow_ne_zero`, `pow_pos`, `pow_succ`, `pow_succ'`, `pow_zero`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_zero`, `two_ne_zero`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (16): `Continuous.inner`, `Continuous.norm`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_two`, `ENNReal.toReal_rpow`, `Real.continuousAt_rpow_const`, `Real.continuous_rpow_const`, `Real.enorm_eq_ofReal_abs`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.rpow_two`, `norm_nonneg`, `ofReal_norm`, `toReal_enorm`
- Mathlib.Basic (15): `ENNReal.inv_mul_cancel`, `ENNReal.mul_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_le_coe`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `SetLike.mem_coe`
- Mathlib.Data (16): `Finset.le_sup'_iff`, `Finset.mem_range`, `Finset.nonempty_range_add_one`, `Nat.cast_mul`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Set.ext`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_ofPred_eq`, `Set.range_comp`, `Set.subset_univ`, `Set.univ_prod_univ`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (78): `Continuous.comp_stronglyMeasurable`, `Integrable.norm_condExp_rpow_le`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.indicator`, `Measurable.mono`, `Measurable.pow_const`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.L2.inner_indicatorConstLp_one`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.enorm`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.mono`, `MeasureTheory.StronglyMeasurable.norm`, `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_congr_ae`, `MeasureTheory.condExp_of_aestronglyMeasurable'`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integrable_condExp`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_ae`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.stronglyMeasurable_const`, `Monotone.measure_iUnion`, `Real.volume_singleton`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_eq_fun`, `measure_Icc_lt_top`
- Mathlib.Order (36): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.mono_left`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.lt_or_eq`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.mem_iUnion`, `bot_le`, `iSup_le`, `inf_of_le_left`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_iSup_iff`, `lt_of_le_of_lt`, `lt_of_not_ge`, `min_eq_left`, `min_le_min_right`, `min_le_right`, `min_self`, `monotone_nat_of_le_succ`
- Mathlib.Probability (15): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Martingale.condExp_ae_eq`, `MeasureTheory.Martingale.stronglyMeasurable`, `MeasureTheory.maximal_ineq`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (22): `Continuous.comp`, `ContinuousAt.div`, `ContinuousAt.tendsto`, `DenseRange.induction_on`, `ENNReal.Tendsto.mul_const`, `ENNReal.tendsto_ofReal`, `Ioo_mem_nhdsLT`, `Metric.isOpen_iff`, `NNReal.dist_eq`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuousAt_const`, `continuous_const`, `continuous_id`, `dist_self`, `ge_of_tendsto`, `isClosed_eq`, `isOpen_lt`, `nhdsWithin_le_nhds`

The proof also uses 507 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
