---
note: "Ito-Integral-Properties"
lean_digest: "sha256:be7c09e993c982b9fa3f393e781690321d86187ece39378adeedb21a615e79b9"
---

<!-- generated:start -->
# Proof of Additivity, linearity, mean zero and measurability of the Itô integral

The record of the Lean proof of [[Ito-Integral-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.itoIntegral_add_itoIntegral`, in `AnalysisBase.Stochastic.ItoIntegralProperties`
- `AnalysisBase.Stochastic.itoIntegral_const_mul_add`, in `AnalysisBase.Stochastic.ItoIntegralProperties`
- `AnalysisBase.Stochastic.integral_itoIntegral`, in `AnalysisBase.Stochastic.ItoIntegralProperties`
- `AnalysisBase.Stochastic.aestronglyMeasurable_itoIntegral`, in `AnalysisBase.Stochastic.ItoIntegralProperties`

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

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Ito-Class-Closed]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finsupp.induction_linear`, `Finsupp.sum.eq_1`, `LinearMap.coe_range`, `LinearMap.mem_range_self`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply`, `Real.ringHom_apply`, `RingHom.id_apply`, `Set.indicator_apply`, `Set.indicator_of_notMem`, `Submodule.coe_add`, `Submodule.coe_smul`, `abs_zero`, `map_add`, `map_zero`, `mul_one`, `one_le_two`, `one_mul`, `smul_add`, `smul_eq_mul`, `sub_zero`, `zero_add`, `zero_le`
- Mathlib.Analysis (1): `Continuous.inner`
- Mathlib.Basic (3): `ENNReal.toReal_mono`, `NNReal.coe_le_coe`, `SetLike.mem_coe`
- Mathlib.Data (5): `Set.image_mono`, `Set.image_singleton`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.range_comp`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Finsupp.linearCombination_apply`, `Finsupp.linearCombination_single`
- Mathlib.MeasureTheory (59): `Finset.measurable_sum`, `Measurable.add`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.const_mul`, `Measurable.mono`, `Measurable.mul`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isClosed_aestronglyMeasurable`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.stronglyMeasurable_const`, `Real.volume_singleton`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_const`, `measure_Icc_lt_top`
- Mathlib.Order (34): `Eq.ge`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `Set.Icc_subset_Icc`, `Set.mem_Ico`, `le_max_left`, `le_max_right`, `le_min`, `le_refl`, `le_rfl`, `le_total`, `lt_max_iff`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `max_eq_left`, `max_eq_right`, `max_le`, `max_le_iff`, `max_le_max`, `min_eq_left`, `min_eq_right`, `min_le_min`, `min_le_right`, `not_le`, `not_lt`
- Mathlib.Probability (12): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`
- Mathlib.Topology (12): `Continuous.comp`, `DenseRange.equalizer`, `DenseRange.induction_on`, `IsClosed.preimage`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Topology.IsEmbedding.isInducing`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsInducing.dense_iff`, `continuous_const`, `continuous_id`, `isClosed_eq`

The proof also uses 320 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
