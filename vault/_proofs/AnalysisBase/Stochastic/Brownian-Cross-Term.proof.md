---
note: "Brownian-Cross-Term"
lean_digest: "sha256:bff5faba465cbce42ec08aa923cd461c5e17103439f1d9e37b89dd436b3c3157"
---

<!-- generated:start -->
# Proof of The cross term of time and Brownian increments vanishes

The record of the Lean proof of [[Brownian-Cross-Term]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.integral_sq_sum_mul_mul_inc`, in `AnalysisBase.Stochastic.BrownianCrossTerm`
- `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc`, in `AnalysisBase.Stochastic.BrownianCrossTerm`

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

- Mathlib.Algebra (30): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_eq_single_of_mem`, `Finset.sum_le_sum`, `Finset.sum_mul_sum`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Nat.cast_ne_zero`, `abs_nonneg`, `abs_of_nonneg`, `div_le_div_of_nonneg_right`, `div_one`, `mul_assoc`, `mul_le_mul'`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pow`, `neg_eq_zero`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `pow_nonneg`, `sq`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `two_ne_zero`, `zero_le`
- Mathlib.Analysis (5): `Filter.Tendsto.rpow_const`, `Real.norm_eq_abs`, `Real.rpow_two`, `Real.zero_rpow`, `tendsto_const_div_atTop_nhds_zero_nat`
- Mathlib.Basic (5): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `NNReal.coe_natCast`, `NNReal.coe_nonneg`
- Mathlib.Data (7): `Finset.card_range`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Nat.mono_cast`
- Mathlib.MeasureTheory (26): `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.const_mul`, `Measurable.mono`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.mul_const`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.probReal_univ`, `measurable_id`
- Mathlib.Order (11): `Eq.trans_le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `Filter.eventually_ne_atTop`, `LT.lt.le`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_ne'`, `lt_or_gt_of_ne`
- Mathlib.Probability (19): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (6): `ENNReal.tendsto_ofReal`, `Filter.Tendsto.mul`, `Real.dist_eq`, `coe_nndist`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 365 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
