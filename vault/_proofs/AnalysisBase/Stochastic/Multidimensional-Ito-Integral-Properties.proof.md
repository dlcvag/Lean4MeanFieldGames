---
note: "Multidimensional-Ito-Integral-Properties"
lean_digest: "sha256:3d54e42d1e81b6c7c4c16aa2ea5ab5d64a9fc48de472a0152e3effe65faa6223"
---

<!-- generated:start -->
# Proof of Properties of the multidimensional Itô integral

The record of the Lean proof of [[Multidimensional-Ito-Integral-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.itoIntegralMatrix_add_itoIntegralMatrix`, in `AnalysisBase.Stochastic.ItoIntegralMultidim`
- `AnalysisBase.Stochastic.itoIntegralMatrix_const_mul_add`, in `AnalysisBase.Stochastic.ItoIntegralMultidim`
- `AnalysisBase.Stochastic.integral_itoIntegralMatrix`, in `AnalysisBase.Stochastic.ItoIntegralMultidim`
- `AnalysisBase.Stochastic.aestronglyMeasurable_itoIntegralMatrix`, in `AnalysisBase.Stochastic.ItoIntegralMultidim`
- `AnalysisBase.Stochastic.martingale_itoIntegralMatrix`, in `AnalysisBase.Stochastic.ItoIntegralMultidim`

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
- [[Multidimensional-Ito-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Finset.smul_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_induction`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply`, `Set.indicator_mul_left`, `add_zero`, `map_zero`, `one_le_two`, `smul_eq_mul`, `sub_zero`, `zero_le`
- Mathlib.Analysis (1): `Continuous.inner`
- Mathlib.Basic (3): `NNReal.coe_le_coe`, `SetLike.mem_coe`, `isEmpty_or_nonempty`
- Mathlib.Data (9): `Finset.univ_eq_empty`, `Set.ext`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.range_comp`, `Set.subset_univ`, `Set.univ_prod_univ`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (64): `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.indicator`, `Measurable.mono`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.L2.inner_indicatorConstLp_one`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_finsetSum`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`, `MeasureTheory.ae_iff`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_congr_ae`, `MeasureTheory.condExp_finsetSum`, `MeasureTheory.condExp_of_aestronglyMeasurable'`, `MeasureTheory.condExp_zero`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.stronglyMeasurable_const`, `Real.volume_singleton`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_eq_fun`, `measure_Icc_lt_top`
- Mathlib.Order (14): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.lt_or_eq`, `LT.lt.ne`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `bot_le`, `le_rfl`, `lt_of_le_of_lt`
- Mathlib.Probability (12): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (10): `Continuous.comp`, `DenseRange.induction_on`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuous_const`, `continuous_id`, `isClosed_eq`

The proof also uses 268 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
