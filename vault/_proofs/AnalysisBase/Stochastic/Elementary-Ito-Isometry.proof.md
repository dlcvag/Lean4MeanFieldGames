---
note: "Elementary-Ito-Isometry"
lean_digest: "sha256:bd77645c146ef9f4b994dabe47c1b5b72a96cb44f3db73ed305b9e63561e970a"
---

<!-- generated:start -->
# Proof of The Itô isometry for elementary processes

The record of the Lean proof of [[Elementary-Ito-Isometry]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.ElementaryGen.toLp_ae_eq`, in `AnalysisBase.Stochastic.ItoIsometry`
- `AnalysisBase.Stochastic.ElementaryGen.integral_ae_eq`, in `AnalysisBase.Stochastic.ItoIsometry`
- `AnalysisBase.Stochastic.norm_elementaryIntegral`, in `AnalysisBase.Stochastic.ItoIsometry`
- `AnalysisBase.Stochastic.integral_sq_elementary`, in `AnalysisBase.Stochastic.ItoIsometry`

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
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Finset.sum_congr`, `Finsupp.sum.eq_1`, `Pi.smul_apply`, `Set.indicator_apply`, `Set.inter_indicator_one`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_zero`, `conj_trivial`, `mul_comm`, `mul_le_mul`, `one_mul`, `smul_eq_mul`, `sq_eq_sq₀`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (8): `Real.norm_eq_abs`, `inner_sum`, `norm_nonneg`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `real_inner_smul_right`, `sum_inner`
- Mathlib.Basic (3): `ENNReal.toReal_ofReal'`, `NNReal.coe_le_coe`, `NNReal.coe_lt_coe`
- Mathlib.Data (1): `Set.ext`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (42): `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.inter`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator_one`, `MeasureTheory.integral_prod_mul`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_top_of_bound`, `Real.volume_Ico`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_fst`, `measurable_id`, `measurable_one`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Ico_inter_Ico`, `inf_le_of_left_le`, `le_inf`, `le_rfl`, `le_sup_of_le_left`, `le_total`, `lt_of_le_of_lt`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `sup_eq_right`
- Mathlib.Probability (19): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (2): `Real.dist_eq`, `coe_nndist`

The proof also uses 295 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
