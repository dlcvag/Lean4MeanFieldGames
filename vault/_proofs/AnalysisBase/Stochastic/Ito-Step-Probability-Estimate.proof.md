---
note: "Ito-Step-Probability-Estimate"
lean_digest: "sha256:eb7aacc21f5981edde56500f4e536d8cc0d426686da84d03a7e4339e5af8e2c9"
---

<!-- generated:start -->
# Proof of A probability estimate for the Itô integral of a step process

The record of the Lean proof of [[Ito-Step-Probability-Estimate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.measure_abs_sum_mul_inc_ge_le`, in `AnalysisBase.Stochastic.ItoStepEstimate`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Finset.sum_congr`, `Finset.sum_eq_single_of_mem`, `Finset.sum_le_sum`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_mul_sum`, `Finset.sum_nonneg`, `Finset.sum_range_succ`, `Set.indicator_apply`, `abs_nonneg`, `abs_of_nonneg`, `abs_zero`, `add_le_add`, `add_zero`, `le_div_iff₀`, `mul_comm`, `mul_nonneg`, `one_mul`, `pow_le_pow_left₀`, `pow_pos`, `sq`, `sq_abs`, `sq_nonneg`, `sub_nonneg`, `sub_zero`, `zero_pow`
- Mathlib.Analysis (1): `Real.norm_eq_abs`
- Mathlib.Basic (2): `ENNReal.ofReal_le_ofReal`, `NNReal.coe_le_coe`
- Mathlib.Data (3): `Finset.mem_range`, `Finset.range_subset_range`, `Nat.cast_zero`
- Mathlib.MeasureTheory (32): `Finset.measurable_sum`, `Measurable.aestronglyMeasurable`, `Measurable.comap_le`, `Measurable.indicator`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.pow_const`, `Measurable.sub`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_const`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_union_le`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, `MeasureTheory.ofReal_measureReal`, `MeasureTheory.probReal_univ`, `measurableSet_Iic`, `measurable_id`
- Mathlib.Order (9): `Eq.le`, `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `le_of_not_gt`, `le_rfl`, `lt_or_gt_of_ne`, `not_lt`
- Mathlib.Probability (19): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.integrable_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (2): `Real.dist_eq`, `coe_nndist`

The proof also uses 258 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
