---
note: "Ito-Representation-Theorem"
lean_digest: "sha256:c0ed7801524911b5d8b8166c971483ccca33985b8b7da76cec102df6aa8386d2"
---

<!-- generated:start -->
# Proof of The Itô representation theorem

The record of the Lean proof of [[Ito-Representation-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_itoIntegral_representation`, in `AnalysisBase.Stochastic.MartingaleRepresentation`
- `AnalysisBase.Stochastic.itoIntegral_representation_unique`, in `AnalysisBase.Stochastic.MartingaleRepresentation`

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
- [[Ito-Integral]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
- [[Ito-Process]]
- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-Closed]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]
- [[Brownian-Motion-Natural-Filtration]]
- [[Brownian-Motion-Augmented-Filtration]]
- [[Ito-Integral-W-Properties]]
- [[Ito-Formula]]
- [[Ito-Integral-Properties]]
- [[Ito-Isometry]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (73): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Fin.sum_univ_castSucc`, `Finset.abs_sum_le_sum_abs`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_eq_zero`, `Finset.sum_le_sum`, `Finsupp.sum.eq_1`, `Finsupp.sum_finsetSum_index`, `Finsupp.sum_single_index`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.sub_apply`, `Set.indicator_apply`, `Set.indicator_mul_left`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Submodule.sub_mem`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_one`, `abs_pos_of_pos`, `abs_zero`, `add_mul`, `add_zero`, `conj_trivial`, `div_le_div_of_nonneg_right`, `even_two_mul`, `le_abs_self`, `le_add_of_nonneg_left`, `lt_add_one`, `max_zero_sub_max_neg_zero_eq_self`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_one`, `mul_pow`, `neg_add_cancel`, `neg_eq_zero`, `neg_le_abs`, `neg_mul`, `neg_smul`, `neg_zero`, `nsmul_eq_mul`, `one_le_two`, `one_mul`, `one_smul`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`, `zero_le`, `zero_le_one`, `zero_nsmul`, `zero_pow`
- Mathlib.Analysis (34): `AddMonoidHomClass.isometry_of_norm`, `Complex.continuous_ofReal`, `Complex.exp_ofReal_mul_I_im`, `Complex.exp_ofReal_mul_I_re`, `Complex.norm_exp_ofReal_mul_I`, `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.exp`, `ContDiff.snd`, `ContDiffOn.continuousOn`, `Continuous.cexp`, `Continuous.inner`, `HasDerivAt.add_const`, `HasDerivAt.deriv`, `HasDerivAt.exp`, `RCLike.inner_apply`, `Real.enorm_eq_ofReal`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_nat_mul`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Submodule.inner_right_of_mem_orthogonal`, `Submodule.starProjection_apply_mem`, `Submodule.sub_starProjection_mem_orthogonal`, `contDiff_const`, `contDiff_id`, `derivWithin_fun_const`, `dist_eq_norm`, `hasDerivAt_id'`, `norm_indicator_le_norm_self`, `norm_mul`, `ofReal_norm`
- Mathlib.Basic (18): `Complex.ext`, `Complex.im_ofReal_mul`, `Complex.ofReal_sub`, `Complex.re_ofReal_mul`, `Complex.zero_im`, `Complex.zero_re`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_eq_zero_iff`, `ENNReal.toReal_lt_of_lt_ofReal`, `Iff.not`, `NNReal.abs_eq`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `SetLike.mem_coe`
- Mathlib.Data (14): `Finset.exists_max_image`, `Finset.mem_univ`, `Finset.univ_eq_empty`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.range_comp`
- Mathlib.LinearAlgebra (5): `Finsupp.linearCombination_apply`, `LinearMap.pi_apply_eq_sum_univ`, `Submodule.mem_span_set'`, `Submodule.span_le`, `Submodule.subset_span`
- Mathlib.Logic (1): `Equiv.symm_apply_apply`
- Mathlib.MeasureTheory (167): `AEMeasurable.aestronglyMeasurable`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousLinearMap.measurable`, `Finset.measurable_sum`, `IsPiSystem.comap`, `Measurable.add`, `Measurable.add_const`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.cexp`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.complex_ofReal`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.exp`, `Measurable.fun_comp`, `Measurable.indicator`, `Measurable.max`, `Measurable.min`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.neg`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `Measurable.sub_const`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.compl`, `MeasurableSet.empty`, `MeasurableSet.iUnion`, `MeasurableSet.preimage`, `MeasurableSet.univ`, `MeasurableSpace.comap_generateFrom`, `MeasurableSpace.generateFrom_le`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.HasFiniteIntegral.eq_1`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.lintegral_lt_top`, `MeasureTheory.Integrable.mono`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.ofReal`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.L2.inner_def`, `MeasureTheory.L2.inner_indicatorConstLp_one`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_const`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.ext_of_charFunDual`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measure_univ_eq_zero`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.zero'`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_empty`, `MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite'`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.charFunDual_apply`, `MeasureTheory.continuousWithinAt_of_dominated`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.generateFrom_measurableCylinders`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integrable_withDensity_iff`, `MeasureTheory.integral_add'`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_map`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isClosed_aestronglyMeasurable`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.isFiniteMeasure_withDensity_ofReal`, `MeasureTheory.isPiSystem_measurableCylinders`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_prod`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable`, `MeasureTheory.mem_measurableCylinders`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_compl`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.stronglyMeasurable_const`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.withDensity_apply`, `Real.measurable_exp`, `Real.volume_singleton`, `integral_im`, `integral_re`, `integral_withDensity_eq_integral_toReal_smul`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_coe_nnreal_real`, `measurable_const`, `measurable_fst`, `measurable_one`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (40): `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.compl`, `Filter.EventuallyEqSet.countable_iUnion`, `Filter.EventuallyEqSet.rfl`, `Filter.eventually_all_finset`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.mem_Ici`, `Set.mem_Ico`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_sup_of_le_left`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_or_gt_of_ne`, `max_eq_left`, `max_le`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `not_le`, `sup_le`, `sup_of_le_left`
- Mathlib.Probability (27): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Filtration.natural_eq_comap`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.StronglyAdapted.adapted`, `ProbabilityTheory.HasGaussianLaw.map_eq_gaussianReal`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.comp_right`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_fun_sum`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsGaussianProcess.smul`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.complexMGF.eq_1`, `ProbabilityTheory.eqOn_complexMGF_of_mgf'`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.mgf.eq_1`, `ProbabilityTheory.mgf_gaussianReal`, `ProbabilityTheory.mgf_pos_iff`, `ProbabilityTheory.mgf_zero'`
- Mathlib.Topology (45): `AntilipschitzWith.isClosed_range`, `Continuous.comp`, `Continuous.comp'`, `Continuous.fst`, `Continuous.min`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.prodMk_right`, `Continuous.snd`, `Continuous.sub`, `Continuous.sup`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `DenseRange.induction_on`, `Iio_mem_nhds`, `IsClosed.closure_eq`, `IsClosed.preimage`, `Isometry.antilipschitzWith`, `Isometry.uniformContinuous`, `Metric.mem_closure_iff`, `NNReal.continuous_coe`, `Real.dist_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Submodule.topologicalClosure_minimal`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `coe_nndist`, `continuousAt_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_mul_const`, `eventually_gt_nhds`, `eventually_lt_nhds`, `interior_univ`, `isClosed_eq`, `tsum_zero`

The proof also uses 681 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
