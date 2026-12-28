---
note: "Ito-Process-Brownian-Square"
lean_digest: "sha256:64d68caa152dbf93b6e3b2c0a5b83c74339c7827a14631c2aaac46b589b12e3c"
---

<!-- generated:start -->
# Proof of d(½B_t²) = ½ dt + B_t dB_t

The record of the Lean proof of [[Ito-Process-Brownian-Square]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.isItoProcess_brownian_sq`, in `AnalysisBase.Stochastic.ItoProcess`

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

- [[Ito-Integral-Brownian]]
- [[Ito-Integral-W-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `abs_of_nonneg`, `sq_abs`, `sub_nonneg`, `sub_zero`, `zero_le`
- Mathlib.Analysis (3): `Real.norm_eq_abs`, `enorm_lt_top`, `norm_pow`
- Mathlib.Basic (5): `ENNReal.mul_lt_top`, `ENNReal.toReal_ofReal`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `NNReal.coe_zero`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.MeasureTheory (25): `Continuous.aestronglyMeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.pow_const`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_const`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_two_iff_integrable_sq`, `Real.volume_Icc`, `measurableSet_Icc`, `measurableSet_Ici`, `measurable_const`, `measure_Icc_lt_top`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `lt_of_le_of_lt`
- Mathlib.Probability (11): `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.integral_eq`, `ProbabilityTheory.HasLaw.variance_eq`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.integral_id_gaussianReal`, `ProbabilityTheory.variance_id_gaussianReal`, `ProbabilityTheory.variance_of_integral_eq_zero`
- Mathlib.Topology (3): `NNReal.continuous_coe`, `Real.dist_eq`, `coe_nndist`

The proof also uses 220 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
