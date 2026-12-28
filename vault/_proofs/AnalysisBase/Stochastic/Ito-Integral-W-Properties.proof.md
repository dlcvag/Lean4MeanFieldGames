---
note: "Ito-Integral-W-Properties"
lean_digest: "sha256:0117c4d4cb3563b9b7a3ad63112bda90d76dfd8cf12d787ca7238455748a9db6"
---

<!-- generated:start -->
# Proof of The Itô integral on W(S, T): limit along every approximating sequence, and agreement on V(S, T)

The record of the Lean proof of [[Ito-Integral-W-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.mem_itoClassW_of_memLp`, in `AnalysisBase.Stochastic.ItoIntegralW`
- `AnalysisBase.Stochastic.tendstoInMeasure_itoIntegralW`, in `AnalysisBase.Stochastic.ItoIntegralW`
- `AnalysisBase.Stochastic.itoIntegralW_ae_eq_itoIntegral`, in `AnalysisBase.Stochastic.ItoIntegralW`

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
- [[Mathlib-Lintegral]]
- [[Ito-Class-W]]
- [[Ito-Integral]]
- [[Ito-Integral-W]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]
- [[Ito-Integral-W-Convergence]]
- [[Ito-Integral-W-Uniqueness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Finset.sum_congr`, `Finsupp.sum.eq_1`, `LinearMap.mem_range`, `LinearMap.mem_range_self`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `div_pos`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq_abs`, `two_ne_zero`, `zero_le`, `zero_pow`
- Mathlib.Analysis (6): `ENNReal.rpow_mul`, `ENNReal.rpow_natCast`, `ENNReal.rpow_one`, `ENNReal.rpow_two`, `Real.enorm_eq_ofReal_abs`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (10): `ENNReal.div_le_div_right`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `ENNReal.zero_div`, `NNReal.coe_le_coe`, `SetLike.mem_coe`
- Mathlib.Data (2): `Nat.cast_nonneg'`, `Nat.cast_one`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (38): `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.indicator`, `Measurable.lintegral_prod_left'`, `Measurable.mono`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.lintegral_lt_top`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.edist_def`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.TendstoInMeasure.congr_right`, `MeasureTheory.ae_lt_top`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.meas_ge_le_lintegral_div`, `MeasureTheory.measure_mono`, `MeasureTheory.tendstoInMeasure_ae_unique`, `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`, `measurableSet_Ici`, `measurableSet_Ico`, `measurable_fst`, `measurable_one`, `measurable_prodMk_right`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (12): `Filter.EventuallyEq.sub`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_rfl`, `lt_of_le_of_lt`
- Mathlib.Probability (3): `MeasureTheory.Filtration.le`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (15): `Continuous.tendsto`, `ENNReal.Tendsto.div_const`, `ENNReal.continuous_pow`, `ENNReal.tendsto_ofReal`, `Metric.mem_closure_iff`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `dist_comm`, `dist_nonneg`, `edist_lt_ofReal`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_subtype_rng`

The proof also uses 356 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
