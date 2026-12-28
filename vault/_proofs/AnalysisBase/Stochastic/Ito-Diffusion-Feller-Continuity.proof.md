---
note: "Ito-Diffusion-Feller-Continuity"
lean_digest: "sha256:ffbfb7192cc3a782b8a0964b7575ef78b8d6cd229d9ec9fa2629faada184a7dd"
---

<!-- generated:start -->
# Proof of Itô diffusions are Feller-continuous

The record of the Lean proof of [[Ito-Diffusion-Feller-Continuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.lowerSemicontinuous_lintegral_comp_of_isItoDiffusion`, in `AnalysisBase.Stochastic.FellerContinuity`
- `AnalysisBase.Stochastic.continuous_integral_comp_apply_of_isItoDiffusion`, in `AnalysisBase.Stochastic.FellerContinuity`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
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
- [[Filtered-Brownian-Motion-Multidim]]
- [[Mathlib-Lintegral]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Diffusion]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class-W]]
- [[Ito-Integral]]
- [[Mathlib-Integrable]]
- [[SDE-Solution]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]
- [[Ito-Integral-W-Properties]]
- [[Ito-Isometry]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (74): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_single`, `Finset.sum_le_sum`, `Finset.sum_mul_sum`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Pi.add_apply`, `Pi.sub_apply`, `Set.indicator_of_mem`, `abs_abs`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_assoc`, `add_le_add`, `add_mul`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_zero`, `bot_eq_zero'`, `conj_trivial`, `div_eq_mul_inv`, `div_lt_iff₀`, `even_two_mul`, `exists_nat_gt`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_add_tsub`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_right_comm`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_le_two`, `one_mul`, `one_smul`, `pow_le_pow_left₀`, `sq`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `tsub_eq_zero_iff_le`, `tsub_le_iff_left`, `tsub_le_self`, `two_ne_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (39): `Continuous.inner`, `Continuous.rexp`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_ofNat`, `ENNReal.rpow_two`, `ENNReal.zero_rpow_of_pos`, `EuclideanSpace.norm_eq`, `EuclideanSpace.real_norm_sq_eq`, `Filter.Tendsto.ennrpow_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `PiLp.norm_apply_le`, `Real.abs_le_sqrt`, `Real.enorm_eq_ofReal_abs`, `Real.exp_monotone`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.one_le_exp`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq_eq_abs`, `continuous_enorm`, `dist_eq_norm`, `edist_eq_enorm_sub`, `enorm_neg`, `enorm_norm`, `enorm_zero`, `hasDerivAt_id`, `inner_sum`, `norm_add_le`, `norm_nonneg`, `ofReal_norm`, `real_inner_smul_left`, `real_inner_smul_right`, `sum_inner`
- Mathlib.Basic (28): `ENNReal.add_lt_top`, `ENNReal.add_ne_top`, `ENNReal.coe_ne_top`, `ENNReal.exists_nnreal_pos_mul_lt`, `ENNReal.half_lt_self`, `ENNReal.inv_ne_zero`, `ENNReal.mul_ne_top`, `ENNReal.mul_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `NNReal.coe_le_coe`, `NNReal.coe_mono`, `NNReal.coe_nonneg`, `NNReal.coe_zero`, `NNReal.range_coe`, `Real.le_coe_toNNReal`, `SetLike.mem_coe`, `eq_or_ne`
- Mathlib.Data (12): `Finset.le_sup`, `Finset.le_sup_iff`, `Finset.mem_singleton_self`, `Finset.mem_univ`, `Fintype.sum_prod_type`, `Nat.cast_one`, `Nat.cast_succ`, `Nat.cast_zero`, `Set.ext`, `Set.inter_eq_left`, `Set.mem_ofPred_eq`, `Set.range_comp`
- Mathlib.Logic (1): `Equiv.symm_apply_apply`
- Mathlib.MeasureTheory (126): `AEMeasurable.add`, `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.pow_const`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Finset.aemeasurable_fun_sum`, `Finset.measurable_fun_sum`, `LowerSemicontinuous.measurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.coe_nnreal_real`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.exp`, `Measurable.lintegral_prod_left`, `Measurable.lintegral_prod_right'`, `Measurable.mono`, `Measurable.mul`, `Measurable.norm`, `Measurable.of_uncurry_left`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.map_comap`, `MeasurableEmbedding.restrict_map`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.ae_prod_iff_ae_ae`, `MeasureTheory.Measure.measure_univ_ne_zero`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.of_le`, `MeasureTheory.MemLp.sub`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.TendstoInMeasure.tendstoInDistribution`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.hasFiniteIntegral_iff_ofReal`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_finsetSum'`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_liminf_le`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_map`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_fn'`, `MeasureTheory.lintegral_one`, `MeasureTheory.lintegral_prod`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_iUnion_fintype_le`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_iff`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.ofReal_measureReal`, `MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `Real.volume_Icc`, `Topology.IsClosedEmbedding.measurableEmbedding`, `comap_measurable`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_le`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_id'`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_prodMk_left`, `measurable_prodMk_right`, `measurable_snd`, `measurable_swap`, `measure_Icc_lt_top`
- Mathlib.Order (42): `Eq.ge`, `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.exists_seq_forall_of_frequently`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_const`, `Filter.liminf_le_liminf`, `Filter.liminf_le_liminf_of_le`, `Filter.mp_mem`, `Filter.not_eventually`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Ici_self`, `Set.mem_iUnion`, `iSup₂_le`, `le_antisymm`, `le_iSup₂`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_of_le_of_lt`, `lt_top_iff_ne_top`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `min_le_right`, `ne_top_of_le_ne_top`, `not_le`, `not_lt`
- Mathlib.Probability (15): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (32): `Continuous.comp`, `Continuous.const_mul`, `Continuous.tendsto`, `ContinuousOn.mono`, `DenseRange.induction_on₂`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.pow`, `Filter.Tendsto.sub_const`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `LowerSemicontinuous.le_liminf`, `NNReal.continuous_coe`, `NNReal.isClosedEmbedding_coe`, `Real.dist_eq`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_iff_seqContinuous`, `continuous_pi`, `continuous_snd`, `edist_pi_def`, `isClosed_eq`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_iff_edist_tendsto_0`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`
- TauCeti.MeasureTheory (1): `TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq`

The proof also uses 586 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
