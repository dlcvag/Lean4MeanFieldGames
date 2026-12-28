---
note: "Geometric-Brownian-Motion"
lean_digest: "sha256:2ffc216014efa89bcc642cc156e0ce9561866d2b091cb1338f18f44e3df498f2"
---

<!-- generated:start -->
# Proof of Geometric Brownian motion solves the population growth equation

The record of the Lean proof of [[Geometric-Brownian-Motion]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isContinuousItoProcess_geometricBrownian`, in `AnalysisBase.Stochastic.GeometricBrownianMotion`
- `AnalysisBase.Stochastic.integral_geometricBrownian`, in `AnalysisBase.Stochastic.GeometricBrownianMotion`
- `AnalysisBase.Stochastic.ae_eq_geometricBrownian_of_isSDESolution`, in `AnalysisBase.Stochastic.GeometricBrownianMotion`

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
- [[Mathlib-Lintegral]]
- [[Ito-Class-W]]
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Process]]
- [[Continuous-Ito-Process]]
- [[Filtered-Brownian-Motion]]
- [[Filtered-Brownian-Motion-Multidim]]
- [[Mathlib-Integrable]]
- [[SDE-Solution]]

### Used only in the proof

- [[Notation]]
- [[Ito-Integral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Integral-W-Properties]]
- [[Ito-Class-W-Approximation]]
- [[Ito-Formula]]
- [[Ito-Integration-By-Parts]]
- [[SDE-Existence-Uniqueness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Even.pow_nonneg`, `Fin.sum_univ_one`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finsupp.mul_sum`, `Finsupp.sum.eq_1`, `Finsupp.sum_congr`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_nonneg`, `add_div`, `add_le_add`, `add_mul`, `add_zero`, `div_le_iff₀`, `div_pos`, `even_two_mul`, `exists_nat_ge`, `le_abs_self`, `le_div_iff₀`, `le_self_add`, `mul_comm`, `mul_div_cancel_left₀`, `mul_div_cancel₀`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_left_comm`, `mul_nonneg`, `mul_one`, `mul_pow`, `mul_sub`, `one_mul`, `smul_eq_mul`, `smul_sub`, `sq`, `sq_abs`, `sq_nonneg`, `sub_nonneg`, `sub_self`, `sub_zero`, `tsub_le_iff_left`, `zero_add`, `zero_div`, `zero_le`
- Mathlib.Analysis (37): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.exp`, `ContDiff.fst`, `ContDiff.mul`, `ContDiff.snd`, `ContDiffOn.continuousOn`, `EuclideanSpace.norm_eq`, `HasDerivAt.add_const`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivWithinAt.derivWithin`, `PiLp.continuous_apply`, `PiLp.continuous_toLp`, `PiLp.sub_apply`, `Real.enorm_eq_ofReal`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_eq_abs`, `Real.sqrt_sq_eq_abs`, `contDiff_const`, `contDiff_id`, `edist_eq_enorm_sub`, `enorm_lt_top`, `enorm_mul`, `enorm_ne_top`, `enorm_zero`, `hasDerivAt_id'`, `norm_smul`, `ofReal_norm`, `tendsto_const_div_atTop_nhds_zero_nat`, `uniqueDiffOn_Ici`
- Mathlib.Basic (17): `ENNReal.add_halves`, `ENNReal.exists_nat_gt`, `ENNReal.half_pos`, `ENNReal.mul_lt_mul`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_pos`, `ENNReal.zero_ne_top`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (34): `Finset.card_pos`, `Finset.le_max'`, `Finset.max'_le`, `Finset.mem_coe`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_range`, `Finset.mem_union`, `Finset.mem_union_right`, `Finset.min'_le`, `Finset.orderEmbOfFin_last`, `Finset.orderEmbOfFin_mem`, `Finset.orderEmbOfFin_zero`, `Finset.range_orderEmbOfFin`, `Finset.sup_le`, `Finsupp.sum_mapDomain_index`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_succ`, `Nat.cast_zero`, `Nat.find_min`, `Nat.find_spec`, `Nat.mono_cast`, `Set.eq_empty_of_forall_notMem`, `Set.mem_union`, `Set.mem_union_left`, `Set.mem_union_right`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (64): `AEMeasurable.aestronglyMeasurable`, `Continuous.measurable`, `ENNReal.measurable_ofReal`, `Measurable.abs`, `Measurable.aemeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.enorm`, `Measurable.exp`, `Measurable.fun_const_smul`, `Measurable.max`, `Measurable.min`, `Measurable.mono`, `Measurable.mul`, `Measurable.of_eval`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.snd`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_union_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.tendstoInMeasure_of_ne_top`, `MeasureTheory.tendsto_measure_iInter_atTop`, `Real.measurable_exp`, `comap_measurable`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_le`, `measurableSet_lt`, `measurable_coe_nnreal_real`, `measurable_const`, `measurable_enorm`, `measurable_fst`, `measurable_id`, `measurable_id'`, `measurable_prodMk_right`, `measurable_snd`, `measurable_swap`, `measure_Icc_lt_top`
- Mathlib.Order (38): `Eq.ge`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.eventually_all_finset`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `OrderEmbedding.monotone`, `Set.mem_Ici`, `Set.mem_iInter`, `inf_of_le_left`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `max_eq_left`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `min_self`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`
- Mathlib.Probability (18): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasLaw.integrable_fun_comp`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.congr`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.aemeasurable`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integrable_exp_mul_gaussianReal`, `ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''`, `ProbabilityTheory.mgf.eq_1`, `ProbabilityTheory.mgf_gaussianReal`
- Mathlib.Topology (21): `Continuous.comp`, `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.prodMk_right`, `Continuous.snd`, `Continuous.sup`, `ContinuousOn.comp_continuous`, `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.add`, `NNReal.continuous_coe`, `continuousOn_const`, `continuous_const`, `continuous_id'`, `continuous_pi`, `eVariationOn.constant_on`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 639 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
