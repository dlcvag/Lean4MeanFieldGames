---
note: "Ito-Process-Time-Brownian"
lean_digest: "sha256:0e0f57f4de70369471d8bbc4d76b5420a381c7dc292690b0e0ef485d0017f884"
---

<!-- generated:start -->
# Proof of d(t B_t) = B_t dt + t dB_t

The record of the Lean proof of [[Ito-Process-Time-Brownian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isItoProcess_time_mul_brownian`, in `AnalysisBase.Stochastic.ItoProcessTime`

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
- [[Ito-Integral-W]]
- [[Mathlib-Integral]]
- [[Ito-Process]]

### Used only in the proof

- [[Notation]]
- [[Ito-Integral]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Ito-Integral-Time]]
- [[Ito-Integral-W-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `abs_of_nonneg`, `exists_nat_ge`, `one_le_two`, `sq_abs`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_le`
- Mathlib.Analysis (2): `Real.norm_eq_abs`, `norm_pow`
- Mathlib.Basic (3): `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `NNReal.coe_zero`
- Mathlib.Data (1): `Set.inter_eq_left`
- Mathlib.MeasureTheory (28): `Continuous.aestronglyMeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.coe_nnreal_real`, `Measurable.pow_const`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.comp_fst`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.setLIntegral_le_lintegral`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_const`, `measurable_fst`, `measure_Icc_lt_top`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `Set.Icc_subset_Icc`, `le_rfl`, `lt_of_le_of_lt`
- Mathlib.Probability (11): `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (3): `NNReal.continuous_coe`, `Real.dist_eq`, `coe_nndist`

The proof also uses 207 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
