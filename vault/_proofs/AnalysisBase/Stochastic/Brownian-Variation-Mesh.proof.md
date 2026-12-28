---
note: "Brownian-Variation-Mesh"
lean_digest: "sha256:7b78570047537b6c5a2b511bd7caa6108660e35beb60063592f6f96ea9d3fd85"
---

<!-- generated:start -->
# Proof of (dB)² = dt and dt dB = 0 as the mesh of the partitions tends to zero

The record of the Lean proof of [[Brownian-Variation-Mesh]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_sq_inc_sub_sum_mul_of_mesh`, in `AnalysisBase.Stochastic.BrownianVariationMesh`
- `AnalysisBase.Stochastic.tendsto_eLpNorm_sum_mul_mul_inc_of_mesh`, in `AnalysisBase.Stochastic.BrownianVariationMesh`

## Prerequisites

### Used in the statement

- [[Filtered-Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Cross-Term]]
- [[Brownian-Quadratic-Variation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `Finset.mul_sum`, `Finset.sum_le_sum`, `Finset.sum_range_sub`, `abs_nonneg`, `add_nonneg`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_mul`, `pow_nonneg`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_zero`, `two_ne_zero`
- Mathlib.Analysis (4): `Filter.Tendsto.rpow_const`, `Real.norm_eq_abs`, `Real.rpow_two`, `Real.zero_rpow`
- Mathlib.Basic (6): `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_zero`, `ENNReal.toReal_ofNat`, `NNReal.coe_le_coe`, `NNReal.coe_sub`, `NNReal.coe_zero`
- Mathlib.Data (2): `Finset.le_sup`, `Nat.cast_zero`
- Mathlib.MeasureTheory (17): `Continuous.aestronglyMeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.mono`, `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.integrable_norm_pow'`, `MeasureTheory.MemLp.mul_const`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.probReal_univ`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr`, `LE.le.trans`, `le_of_not_gt`, `le_rfl`
- Mathlib.Probability (8): `MeasureTheory.Filtration.le`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasLaw.memLp_comp`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_sub`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.memLp_id_gaussianReal`
- Mathlib.Topology (8): `Continuous.fun_pow`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.pow`, `NNReal.tendsto_coe`, `continuous_id'`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 257 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
