---
note: "Brownian-Quadratic-Variation"
lean_digest: "sha256:b090fa2569e37fa63d19254cb2fc14c3a5644e39cfc37ec2dc46f57d28ada6b4"
---

<!-- generated:start -->
# Proof of (dB)² = dt: the weighted quadratic variation of Brownian motion

The record of the Lean proof of [[Brownian-Quadratic-Variation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.integral_sq_sum_mul_sq_inc_sub_sum_mul`, in `AnalysisBase.Stochastic.BrownianQuadraticVariation`
- `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul`, in `AnalysisBase.Stochastic.BrownianQuadraticVariation`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (38): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_eq_single_of_mem`, `Finset.sum_le_sum`, `Finset.sum_mul_sum`, `Finset.sum_sub_distrib`, `Nat.cast_ne_zero`, `Polynomial.aeval_X`, `Polynomial.derivative_X`, `abs_nonneg`, `abs_of_nonneg`, `div_le_div_of_nonneg_right`, `div_one`, `even_two_mul`, `map_mul`, `map_one`, `map_sub`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pow`, `mul_sub`, `neg_eq_zero`, `nsmul_eq_mul`, `one_le_two`, `one_mul`, `one_ne_zero`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `two_ne_zero`
- Mathlib.Analysis (6): `Filter.Tendsto.rpow_const`, `Real.norm_eq_abs`, `Real.rpow_two`, `Real.sq_sqrt`, `Real.zero_rpow`, `tendsto_const_div_atTop_nhds_zero_nat`
- Mathlib.Basic (7): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`, `NNReal.eq`, `NNReal.mk.congr_simp`
- Mathlib.Data (6): `Finset.card_range`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`
- Mathlib.MeasureTheory (33): `Continuous.aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.mono`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_pow'`, `MeasureTheory.MemLp.mul_const`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.probReal_univ`, `measurable_id`
- Mathlib.Order (11): `Eq.trans_le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `Filter.eventually_ne_atTop`, `LT.lt.le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_or_gt_of_ne`
- Mathlib.Probability (19): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasLaw.integral_comp`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.memLp_comp`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.gaussianReal_map_const_mul`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.memLp_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.RingTheory (2): `Polynomial.hermite_one`, `Polynomial.hermite_succ`
- Mathlib.Topology (10): `Continuous.comp'`, `Continuous.fun_pow`, `Continuous.fun_sub`, `ENNReal.tendsto_ofReal`, `Real.dist_eq`, `coe_nndist`, `continuous_const`, `continuous_id'`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`
- TauCeti.Analysis (1): `TauCeti.integral_hermite_mul_hermite_gaussianReal`

The proof also uses 404 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
