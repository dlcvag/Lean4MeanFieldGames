---
note: "Ito-Isometry"
lean_digest: "sha256:cbe0b52da8a61dedcf371daa53c9bf98eb88579378fe4488b206897a5ebfa2cd"
---

<!-- generated:start -->
# Proof of The Itô isometry

The record of the Lean proof of [[Ito-Isometry]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.integral_sq_itoIntegral`, in `AnalysisBase.Stochastic.ItoDensity`
- `AnalysisBase.Stochastic.tendsto_itoIntegral`, in `AnalysisBase.Stochastic.ItoDensity`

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

- [[Elementary-Processes-Dense]]
- [[Ito-Integral-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Submodule.coe_sub`, `conj_trivial`, `map_sub`
- Mathlib.Analysis (6): `Real.continuous_sqrt`, `Real.sqrt_sq`, `Real.sqrt_zero`, `norm_nonneg`, `real_inner_self_eq_norm_sq`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (1): `NNReal.coe_le_coe`
- Mathlib.MeasureTheory (14): `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.L2.inner_def`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.toLp_sub`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.measure_mono`, `measurableSet_Ici`, `measure_Icc_lt_top`
- Mathlib.Order (7): `Eq.ge`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.tendsto_congr`, `Filter.univ_mem'`, `LT.lt.ne`, `lt_of_le_of_lt`
- Mathlib.Probability (2): `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`
- Mathlib.Topology (1): `Continuous.tendsto`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
