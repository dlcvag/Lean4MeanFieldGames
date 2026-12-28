---
note: "Ito-Class-W-Approximation"
lean_digest: "sha256:38a0494f225031e500a98e0baa03729997b58eac5fcfdc26f5c9bc0c7f0c89e0"
---

<!-- generated:start -->
# Proof of Approximation in probability by elementary processes

The record of the Lean proof of [[Ito-Class-W-Approximation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_elementary_tendsto_lintegral_sq_sub`, in `AnalysisBase.Stochastic.ElementaryApprox`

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
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Filtered-Brownian-Motion]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Elementary-Ito-Isometry]]
- [[Elementary-Processes-Dense]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Even.pow_nonneg`, `Finset.sum_congr`, `Finsupp.sum.eq_1`, `LinearMap.mem_range`, `Nat.le_ceil`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `add_le_add`, `add_zero`, `div_pos`, `even_two_mul`, `le_abs_self`, `mul_comm`, `mul_nonneg`, `mul_pos`, `neg_abs_le`, `pow_le_pow_left₀`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_self`, `two_ne_zero`, `zero_le`, `zero_pow`
- Mathlib.Analysis (7): `ENNReal.rpow_mul`, `ENNReal.rpow_natCast`, `ENNReal.rpow_one`, `ENNReal.rpow_two`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (16): `ENNReal.add_lt_add`, `ENNReal.div_le_div_right`, `ENNReal.mul_lt_mul_left`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `ENNReal.zero_div`, `NNReal.coe_le_coe`, `SetLike.mem_coe`
- Mathlib.Data (7): `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_empty_iff_false`, `Set.mem_union`
- Mathlib.LinearAlgebra (1): `Finsupp.linearCombination_apply`
- Mathlib.MeasureTheory (49): `Finset.measurable_sum`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.indicator`, `Measurable.lintegral_prod_left'`, `Measurable.max`, `Measurable.min`, `Measurable.mono`, `Measurable.mul`, `Measurable.of_uncurry_right`, `Measurable.pow_const`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasurableSet.empty`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.edist_def`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_of_all`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_zero`, `MeasureTheory.meas_ge_le_lintegral_div`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_le`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence`, `MeasureTheory.tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure`, `measurableSet_Ici`, `measurableSet_Ico`, `measurableSet_le`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_one`, `measurable_snd`, `measure_Icc_lt_top`
- Mathlib.Order (25): `Filter.EventuallyEq.sub`, `Filter.Tendsto.comp`, `Filter.eventually_all_finset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_eq`, `le_max_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_le_of_lt`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `min_le_right`, `not_le`
- Mathlib.Probability (1): `MeasureTheory.Filtration.le`
- Mathlib.Topology (12): `Continuous.tendsto`, `ENNReal.Tendsto.div_const`, `ENNReal.continuous_pow`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Metric.mem_closure_iff`, `Submodule.topologicalClosure_coe`, `edist_lt_ofReal`, `tendsto_atTop_of_eventually_const`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tendsto_order`

The proof also uses 404 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
