---
note: "Ito-Integral-Brownian"
lean_digest: "sha256:292bcda9336d6d83e93dab81bc882b3799bb218d0916e1a903606af70e78f7a3"
---

<!-- generated:start -->
# Proof of The Itô integral of Brownian motion

The record of the Lean proof of [[Ito-Integral-Brownian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.itoIntegral_brownian`, in `AnalysisBase.Stochastic.ItoBrownianIntegral`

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

## Theorems used in the proof

- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]
- [[Ito-Isometry]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (55): `CharP.cast_eq_zero`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_eq_single_of_mem`, `Finset.sum_insert`, `Finset.sum_mul`, `Finset.sum_range_sub`, `Finset.sum_range_succ`, `Finsupp.sum_single_index`, `Nat.cast_ne_zero`, `Nat.floor_le`, `Nat.floor_lt`, `Nat.le_ceil`, `Nat.lt_floor_add_one`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_of_nonneg`, `abs_of_nonpos`, `add_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_lt_iff₀`, `div_one`, `le_abs_self`, `le_div_iff₀`, `lt_div_iff₀`, `mul_comm`, `mul_div_cancel_left₀`, `mul_le_mul'`, `mul_lt_mul_of_pos_right`, `mul_one`, `mul_pow`, `neg_abs_le`, `nonpos_iff_eq_zero`, `nsmul_eq_mul`, `one_le_two`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `sq_abs`, `sq_le_sq`, `sq_nonneg`, `sub_add_sub_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_div`, `zero_le`, `zero_pow`
- Mathlib.Analysis (8): `Filter.Tendsto.rpow_const`, `Real.norm_eq_abs`, `Real.rpow_two`, `Real.sq_sqrt`, `Real.zero_rpow`, `enorm_ne_top`, `norm_pow`, `tendsto_const_div_atTop_nhds_zero_nat`
- Mathlib.Basic (11): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `NNReal.coe_zero`, `NNReal.eq`, `NNReal.mk.congr_simp`
- Mathlib.Data (18): `Finset.card_range`, `Finset.induction_on`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Finset.mem_range`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`, `Set.ext`, `Set.image_singleton`, `Set.inter_subset_left`, `Set.mem_prod`, `Set.mem_univ`, `Set.mk_mem_prod`
- Mathlib.MeasureTheory (76): `Continuous.aestronglyMeasurable`, `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.indicator`, `Measurable.max`, `Measurable.min`, `Measurable.mono`, `Measurable.pow_const`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.swap`, `MeasureTheory.Lp.coeFn_finsetSum`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.aemeasurable`, `MeasureTheory.MemLp.comp_snd`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_pow'`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.zero'`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_sub_comm`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator_const`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_finsetSum'`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_Ico`, `Real.volume_singleton`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (35): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.refl`, `Filter.EventuallyEq.sub`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.eventually_all_finset`, `Filter.eventually_ge_atTop`, `Filter.eventually_ne_atTop`, `Filter.mp_mem`, `Filter.tendsto_congr`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_min`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_or_gt_of_ne`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Probability (24): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_comp`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.memLp_comp`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.symm`, `ProbabilityTheory.IndepFun.variance_sum`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.gaussianReal_map_const_mul`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.memLp_id_gaussianReal`, `ProbabilityTheory.variance_eq_integral`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (17): `Continuous.comp'`, `Continuous.fun_pow`, `Continuous.fun_sub`, `ENNReal.Tendsto.const_mul`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul_const`, `NNReal.continuous_coe`, `Real.dist_eq`, `coe_nndist`, `continuous_const`, `continuous_id'`, `ge_of_tendsto`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 530 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
