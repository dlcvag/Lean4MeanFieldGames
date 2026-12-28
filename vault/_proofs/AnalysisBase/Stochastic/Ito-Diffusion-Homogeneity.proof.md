---
note: "Ito-Diffusion-Homogeneity"
lean_digest: "sha256:904f876a81aae7f08e0f37feebbf557fd3bc92ba9cd9328754a5393f169926dd"
---

<!-- generated:start -->
# Proof of Itô diffusions: existence, uniqueness, time-homogeneity and the Markov property

The record of the Lean proof of [[Ito-Diffusion-Homogeneity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_isItoDiffusion`, in `AnalysisBase.Stochastic.ItoDiffusion`
- `AnalysisBase.Stochastic.ae_eq_of_isItoDiffusion`, in `AnalysisBase.Stochastic.ItoDiffusion`
- `AnalysisBase.Stochastic.exists_isItoDiffusion_shift`, in `AnalysisBase.Stochastic.ItoDiffusion`
- `AnalysisBase.Stochastic.map_eq_map_of_isItoDiffusion`, in `AnalysisBase.Stochastic.ItoDiffusion`
- `AnalysisBase.Stochastic.condExp_comp_ae_eq_of_isItoDiffusion`, in `AnalysisBase.Stochastic.ItoDiffusion`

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
- [[SDE-Solution]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-W-Approximation]]
- [[Ito-Integral-W-Properties]]
- [[SDE-Existence-Uniqueness]]
- [[SDE-Weak-Uniqueness]]
- [[Ito-Diffusion-Markov-Property]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (46): `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_nonneg`, `Finsupp.sum.eq_1`, `Finsupp.sum_congr`, `Nat.ceil_le_ceil`, `Nat.le_ceil`, `Pi.smul_apply`, `Set.indicator_apply`, `abs_abs`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_le_add`, `add_le_add_iff_left`, `add_le_add_right`, `add_left_cancel`, `add_lt_add_iff_left`, `add_mul`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_right_injective`, `add_tsub_cancel_left`, `add_tsub_cancel_of_le`, `exists_nat_ge`, `exists_nat_gt`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_of_add_le_add_left`, `le_self_add`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_neg_of_pos`, `one_div`, `one_smul`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_le`, `zero_le_one`
- Mathlib.Analysis (14): `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_ofNat`, `EuclideanSpace.norm_eq`, `PiLp.norm_apply_le`, `Real.abs_le_sqrt`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq_eq_abs`, `dist_eq_norm`, `enorm_norm`, `norm_add_le`, `norm_nonneg`
- Mathlib.Basic (8): `ENNReal.add_lt_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofNat`, `NNReal.coe_add`, `NNReal.coe_le_coe`, `Real.le_coe_toNNReal`
- Mathlib.Data (9): `Finset.le_sup`, `Finset.mem_univ`, `Finsupp.sum_mapDomain_index`, `Fintype.sum_prod_type`, `Nat.cast_le`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_eq_left`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.Logic (1): `Equiv.symm_apply_apply`
- Mathlib.MeasureTheory (73): `Continuous.measurable`, `Finset.measurable_restrict`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.enorm`, `Measurable.ite`, `Measurable.measurableEmbedding`, `Measurable.mono`, `Measurable.norm`, `Measurable.of_uncurry_left`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEmbedding.aemeasurable_map_iff`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.lintegral_map`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.IsProjectiveLimit.unique`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Measure.ae_prod_iff_ae_ae`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_const`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.of_le`, `MeasureTheory.TendstoInMeasure.congr_left`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_map`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_map`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_one`, `MeasureTheory.lintegral_prod`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_preimage_add`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_iff`, `MeasureTheory.tendstoInMeasure_ae_unique`, `Nat.measurable_ceil`, `comap_measurable`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_le`, `measurable_const`, `measurable_from_prod_countable_left`, `measurable_fst`, `measurable_id`, `measurable_pi_apply`, `measurable_pi_iff`, `measurable_prodMk_right`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (26): `Eq.trans_lt`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.eventually_all_finset`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans_le'`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Icc_right`, `Set.Icc_subset_Ici_self`, `Set.mem_Ici`, `Set.mem_Ico`, `Set.mem_Iio`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_of_le_of_lt`
- Mathlib.Probability (8): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.IsPreBrownianReal.shift`, `ProbabilityTheory.iIndepFun.comp`, `ProbabilityTheory.iIndepFun.isProbabilityMeasure`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (15): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `Iio_mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`, `continuous_const`, `continuous_id`

The proof also uses 479 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
