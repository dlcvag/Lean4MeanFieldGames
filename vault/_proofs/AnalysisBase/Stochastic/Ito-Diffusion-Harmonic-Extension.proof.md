---
note: "Ito-Diffusion-Harmonic-Extension"
lean_digest: "sha256:3b1f3c42e814f8aadfb3f2b787ad88938c2d1a1707622ce804d70d388e22934d"
---

<!-- generated:start -->
# Proof of The X-harmonic extension of a boundary function

The record of the Lean proof of [[Ito-Diffusion-Harmonic-Extension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.integral_harmonicExtension_comp_firstExitTime`, in `AnalysisBase.Stochastic.HarmonicExtension`
- `AnalysisBase.Stochastic.hasCharacteristicOperatorAt_harmonicExtension`, in `AnalysisBase.Stochastic.HarmonicExtension`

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
- [[First-Exit-Time]]
- [[Mathlib-Lintegral]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Diffusion]]
- [[Mathlib-Integrable]]
- [[Ito-Diffusion-Characteristic-Operator]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Ito-Class-W]]
- [[Ito-Integral]]
- [[SDE-Solution]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]
- [[Ito-Integral-W-Properties]]
- [[Ito-Isometry]]
- [[Ito-Diffusion-Hitting-Distribution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (82): `CharP.cast_eq_zero`, `Even.neg_pow`, `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_le_sum`, `Finset.sum_mul_sum`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Nonneg.nat_floor_coe`, `Pi.add_apply`, `Pi.sub_apply`, `Set.indicator_of_mem`, `abs_abs`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_assoc`, `add_le_add`, `add_mul`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_zero`, `bot_eq_zero'`, `conj_trivial`, `div_eq_mul_inv`, `div_lt_iff₀`, `even_two_mul`, `exists_nat_gt`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_add_tsub`, `map_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_right_comm`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_le_two`, `one_lt_two`, `one_mul`, `one_smul`, `pos_iff_ne_zero`, `pow_le_pow_left₀`, `sq`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `tsub_eq_zero_iff_le`, `tsub_le_iff_left`, `tsub_le_self`, `two_ne_zero`, `zero_add`, `zero_div`, `zero_le`, `zero_le_one`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (39): `Continuous.inner`, `Continuous.rexp`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_ofNat`, `ENNReal.rpow_two`, `ENNReal.zero_rpow_of_pos`, `EuclideanSpace.norm_eq`, `EuclideanSpace.real_norm_sq_eq`, `Filter.Tendsto.ennrpow_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.exp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.abs_le_sqrt`, `Real.enorm_eq_ofReal_abs`, `Real.exp_monotone`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.one_le_exp`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq_eq_abs`, `dist_eq_norm`, `edist_eq_enorm_sub`, `enorm_neg`, `enorm_norm`, `hasDerivAt_id`, `inner_sum`, `norm_add_le`, `norm_nonneg`, `ofReal_norm`, `real_inner_smul_left`, `real_inner_smul_right`, `sum_inner`, `tendsto_nat_floor_mul_div_atTop`, `tendsto_pow_atTop_atTop_of_one_lt`
- Mathlib.Basic (31): `ENNReal.add_lt_top`, `ENNReal.add_ne_top`, `ENNReal.coe_ne_top`, `ENNReal.exists_nnreal_pos_mul_lt`, `ENNReal.half_lt_self`, `ENNReal.inv_ne_zero`, `ENNReal.mul_ne_top`, `ENNReal.mul_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `NNReal.coe_le_coe`, `NNReal.coe_mono`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `NNReal.coe_zero`, `NNReal.range_coe`, `Real.le_coe_toNNReal`, `SetLike.mem_coe`, `eq_or_ne`, `isEmpty_or_nonempty`
- Mathlib.Data (14): `Finset.le_sup`, `Finset.le_sup_iff`, `Finset.mem_univ`, `Fintype.sum_prod_type`, `Nat.cast_one`, `Nat.cast_succ`, `Nat.cast_zero`, `Set.ext`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_ofPred_eq`, `Set.range_comp`
- Mathlib.Logic (1): `Equiv.symm_apply_apply`
- Mathlib.MeasureTheory (175): `AEMeasurable.add`, `AEMeasurable.ae_eq_mk`, `AEMeasurable.const_mul`, `AEMeasurable.ennreal_ofReal`, `AEMeasurable.measurable_mk`, `AEMeasurable.pow_const`, `BoundedContinuousFunction.lintegral_lt_top_of_nnreal`, `BoundedContinuousFunction.toReal_lintegral_coe_eq_integral`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Finset.aemeasurable_fun_sum`, `Finset.measurable_fun_sum`, `Finset.measurable_restrict`, `HasOuterApproxClosed.tendsto_lintegral_apprSeq`, `IsClosed.measurableSet`, `IsOpen.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.coe_nnreal_real`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.exp`, `Measurable.lintegral_prod_left`, `Measurable.lintegral_prod_right'`, `Measurable.measure_of_isPiSystem_of_isProbabilityMeasure`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.norm`, `Measurable.of_uncurry_left`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `Measurable.untopA`, `Measurable.withTop_coe`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.map_comap`, `MeasurableEmbedding.restrict_map`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.analyticSet_image`, `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.ae_ae_of_ae_bind`, `MeasureTheory.Measure.ae_prod_iff_ae_ae`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurable_coe`, `MeasureTheory.Measure.measure_univ_ne_zero`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_self_of_ae_mem`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.of_le`, `MeasureTheory.MemLp.sub`, `MeasureTheory.NullMeasurable.aemeasurable`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.limUnder`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.TendstoInMeasure.tendstoInDistribution`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_map_iff`, `MeasureTheory.ae_of_ae_map`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.generateFrom_measurableCylinders`, `MeasureTheory.hasFiniteIntegral_iff_ofReal`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_map`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.isPiSystem_measurableCylinders`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_eq_zero_iff'`, `MeasureTheory.lintegral_finsetSum`, `MeasureTheory.lintegral_finsetSum'`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_map`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_fn'`, `MeasureTheory.lintegral_one`, `MeasureTheory.lintegral_prod`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion_fintype_le`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_iff`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.mem_measurableCylinders`, `MeasureTheory.norm_integral_le_of_norm_le_const`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.ofReal_measureReal`, `MeasureTheory.probReal_univ`, `MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `Nat.measurable_floor`, `Real.volume_Icc`, `Real.volume_singleton`, `Topology.IsClosedEmbedding.measurableEmbedding`, `aemeasurable_zero_measure`, `borel_eq_generateFrom_isClosed`, `comap_measurable`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `isPiSystem_isClosed`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_from_prod_countable_left`, `measurable_fst`, `measurable_id`, `measurable_id'`, `measurable_of_Iio`, `measurable_of_tendsto_metrizable`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_prodMk_left`, `measurable_prodMk_right`, `measurable_snd`, `measurable_swap`, `measure_Icc_lt_top`
- Mathlib.Order (50): `Eq.ge`, `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.HasBasis.eventually_iff`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.eventually_inf_principal`, `Filter.eventually_smallSets`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Ici_self`, `Set.mem_Ici`, `Set.mem_iUnion`, `WithTop.coe_lt_coe`, `WithTop.ne_top_iff_exists`, `WithTop.untopD_coe`, `iSup₂_le`, `le_antisymm`, `le_iSup₂`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_of_le_of_lt`, `lt_top_iff_ne_top`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `min_le_right`, `ne_top_of_le_ne_top`, `not_le`, `not_lt`, `sInf_le_sInf`, `sInf_lt_iff`
- Mathlib.Probability (16): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.StronglyMeasurable.integral_kernel`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (43): `BoundedContinuousFunction.continuous`, `Continuous.comp`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.tendsto`, `ContinuousOn.mono`, `DenseRange.induction_on₂`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.pow`, `Filter.Tendsto.limUnder_eq`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `NNReal.continuous_coe`, `NNReal.isClosedEmbedding_coe`, `NNReal.nhds_zero_basis`, `NNReal.tendsto_coe`, `Real.dist_eq`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `closure_minimal`, `continuousOn_univ`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_iff_seqContinuous`, `continuous_pi`, `continuous_snd`, `edist_pi_def`, `exists_mem_nhds_isClosed_subset`, `frontier_subset_closure`, `isClosed_eq`, `isClosed_frontier`, `subset_closure`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_iff_edist_tendsto_0`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_pi_nhds`
- TauCeti.MeasureTheory (2): `TauCeti.MeasureTheory.AnalyticSet.nullMeasurableSet`, `TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq`

The proof also uses 686 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
