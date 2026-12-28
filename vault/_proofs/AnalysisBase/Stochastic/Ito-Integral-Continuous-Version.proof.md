---
note: "Ito-Integral-Continuous-Version"
lean_digest: "sha256:1d8712d34b15d10565871a8047cc1b5f62147ec63ccb208b51c7511496db8fef"
---

<!-- generated:start -->
# Proof of The Itô integral has a continuous version

The record of the Lean proof of [[Ito-Integral-Continuous-Version]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_continuousOn_itoIntegral`, in `AnalysisBase.Stochastic.ItoContinuousVersion`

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

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-Closed]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (85): `CharP.cast_eq_zero`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_induction`, `Finsupp.induction_linear`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.floor_le`, `Nat.floor_le_of_le`, `Nat.lt_floor_add_one`, `Pi.add_apply`, `Pi.mul_apply`, `Pi.smul_apply`, `Pi.sub_apply`, `Pi.zero_apply`, `RingHom.id_apply`, `Set.indicator_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_lt`, `abs_nonneg`, `abs_zero`, `add_comm`, `add_div`, `add_le_add`, `add_mul`, `add_right_comm`, `conj_trivial`, `div_eq_mul_one_div`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one_of_le₀`, `div_lt_iff₀`, `div_one`, `div_pos`, `eq_zero_or_pos`, `exists_pow_lt_of_lt_one`, `half_pos`, `le_div_iff₀`, `lt_div_iff₀`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_cancel_right₀`, `mul_div_mul_right`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_left_comm`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `mul_pow`, `one_div`, `one_div_pow`, `one_le_two`, `one_mul`, `pow_add`, `pow_le_one₀`, `pow_le_pow_left₀`, `pow_le_pow_of_le_one`, `pow_mul`, `pow_mul'`, `pow_ne_zero`, `pow_pos`, `pow_succ`, `pow_succ'`, `pow_zero`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_add_sub_cancel`, `sub_eq_zero`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (24): `Continuous.norm`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_two`, `ENNReal.toReal_rpow`, `Real.continuousAt_rpow_const`, `Real.continuous_rpow_const`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.rpow_two`, `cauchySeq_of_le_geometric`, `dist_eq_norm`, `dist_le_of_le_geometric_of_tendsto`, `norm_add_le`, `norm_nonneg`, `norm_sub_rev`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `summable_geometric_of_lt_one`, `tendsto_pow_atTop_nhds_zero_of_lt_one`, `toReal_enorm`
- Mathlib.Basic (19): `ENNReal.inv_mul_cancel`, `ENNReal.mul_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_ofReal_iff_of_nonneg`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_mono`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_le_coe`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `SetLike.mem_coe`
- Mathlib.Data (17): `Finset.le_sup'_iff`, `Finset.mem_range`, `Finset.nonempty_range_add_one`, `Finsupp.mapDomain_add`, `Finsupp.mapDomain_single`, `Finsupp.mapDomain_zero`, `Finsupp.sum_mapDomain_index`, `Nat.cast_mul`, `Nat.cast_one`, `Nat.cast_pow`, `Nat.cast_zero`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_ofPred_eq`, `Set.range_comp`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Finsupp.linearCombination_apply`, `Finsupp.linearCombination_single`
- Mathlib.MeasureTheory (82): `Continuous.comp_stronglyMeasurable`, `Filter.Eventually.exists_measurable_mem`, `Integrable.norm_condExp_rpow_le`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.enorm`, `MeasureTheory.StronglyMeasurable.limUnder`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.mono`, `MeasureTheory.StronglyMeasurable.norm`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eventually_notMem`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.condExp_condExp_of_le`, `MeasureTheory.condExp_congr_ae`, `MeasureTheory.condExp_mul_of_stronglyMeasurable_left`, `MeasureTheory.condExp_of_stronglyMeasurable`, `MeasureTheory.condExp_sub`, `MeasureTheory.condExp_zero`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.integrable_condExp`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_ae`, `MeasureTheory.measure_mono_null`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `Monotone.measure_iUnion`, `Real.volume_singleton`, `comap_measurable`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_const`, `measurable_id`, `measure_Icc_lt_top`
- Mathlib.Order (54): `Eq.ge`, `Filter.Eventually.mono`, `Filter.EventuallyEq.refl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.mono_left`, `Filter.eventually_all_finset`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Icc`, `Set.mem_Ico`, `Set.mem_iUnion`, `StrictMono.tendsto_atTop`, `iSup_le`, `inf_of_le_left`, `le_antisymm`, `le_iSup₂`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_iSup_iff`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le_max`, `min_eq_left`, `min_eq_right`, `min_le_min`, `min_le_min_right`, `min_le_right`, `min_self`, `monotone_nat_of_le_succ`, `ne_top_of_le_ne_top`, `not_le`
- Mathlib.Probability (18): `MeasureTheory.Adapted.measurable`, `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Martingale.add`, `MeasureTheory.Martingale.condExp_ae_eq`, `MeasureTheory.Martingale.smul`, `MeasureTheory.Martingale.stronglyAdapted`, `MeasureTheory.Martingale.stronglyMeasurable`, `MeasureTheory.Martingale.sub`, `MeasureTheory.condExp_indep_eq`, `MeasureTheory.martingale_zero`, `MeasureTheory.maximal_ineq`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (40): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.min`, `Continuous.mul`, `Continuous.sub`, `ContinuousAt.div`, `ContinuousAt.tendsto`, `DenseRange.exists_dist_lt`, `ENNReal.Tendsto.mul_const`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.tendsto_ofReal`, `ENNReal.tsum_le_tsum`, `Filter.Tendsto.limUnder_eq`, `Ioo_mem_nhdsLT`, `Metric.isOpen_iff`, `Metric.tendstoUniformlyOn_iff`, `NNReal.dist_eq`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Subtype.dist_eq`, `Summable.mul_left`, `TendstoUniformlyOn.continuousOn`, `TendstoUniformlyOn.tendsto_at`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `cauchySeq_tendsto_of_complete`, `continuousAt_const`, `continuousOn_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `dist_comm`, `dist_self`, `ge_of_tendsto`, `isOpen_lt`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 626 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
