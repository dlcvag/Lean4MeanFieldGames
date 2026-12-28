---
note: "Martingale-Representation-Theorem-Multidim"
lean_digest: "sha256:4421ec6ee7c3418f31c67af8c108a88709f634ecd61282bd2faed6029013172d"
---

<!-- generated:start -->
# Proof of The martingale representation theorem in $n$ dimensions

The record of the Lean proof of [[Martingale-Representation-Theorem-Multidim]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_martingale_representation_multidim`, in `AnalysisBase.Stochastic.MartingaleRepresentationMultidim`
- `AnalysisBase.Stochastic.martingale_representation_unique_multidim`, in `AnalysisBase.Stochastic.MartingaleRepresentationMultidim`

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
- [[Ito-Integral]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Filtered-Brownian-Motion-Multidim]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Multidimensional-Brownian-Motion-Natural-Filtration]]
- [[Brownian-Motion-Augmented-Filtration-Multidim]]
- [[Elementary-Ito-Isometry]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-Properties]]
- [[Ito-Isometry]]
- [[Ito-Representation-Theorem-Multidim]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_mul_sum`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Nat.le_ceil`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply`, `Set.indicator_mul_left`, `abs_mul`, `abs_nonneg`, `add_zero`, `conj_trivial`, `map_zero`, `mul_le_mul`, `neg_eq_zero`, `neg_mul`, `one_le_two`, `one_mul`, `smul_eq_mul`, `sq`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_le`
- Mathlib.Analysis (5): `Continuous.inner`, `inner_sum`, `real_inner_smul_left`, `real_inner_smul_right`, `sum_inner`
- Mathlib.Basic (2): `NNReal.coe_le_coe`, `SetLike.mem_coe`
- Mathlib.Data (11): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_univ`, `Set.range_comp`, `Set.subset_univ`, `Set.univ_prod_univ`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (94): `Continuous.measurable`, `Measurable.add`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.L2.inner_def`, `MeasureTheory.L2.inner_indicatorConstLp_one`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.toLp_congr`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_congr_ae`, `MeasureTheory.condExp_const`, `MeasureTheory.condExp_finsetSum`, `MeasureTheory.condExp_of_aestronglyMeasurable'`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integrable_finsetSum'`, `MeasureTheory.integral_add`, `MeasureTheory.integral_condExp`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_iff_of_nonneg`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.stronglyMeasurable_const`, `Nat.measurable_ceil`, `Real.volume_singleton`, `comap_measurable`, `measurableSet_Icc`, `measurableSet_Ici`, `measurableSet_Iic`, `measurable_from_prod_countable_left`, `measurable_fst`, `measurable_id`, `measurable_pi_apply`, `measure_Icc_lt_top`
- Mathlib.Order (25): `Eq.ge`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.filter_mono`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.lt_or_eq`, `LE.le.trans`, `LT.lt.ne`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `le_max_right`, `le_min`, `le_rfl`, `le_total`, `lt_of_le_of_lt`, `max_eq_left`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`
- Mathlib.Probability (17): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.Martingale.condExp_ae_eq`, `MeasureTheory.Martingale.stronglyAdapted`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (13): `Continuous.comp`, `DenseRange.induction_on`, `DenseRange.induction_on₂`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_eq`

The proof also uses 390 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
