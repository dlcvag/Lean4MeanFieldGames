---
note: "Brownian-Motion-Gaussian"
lean_digest: "sha256:d00ce5e2c8213943278f19bf0407de814ef577abacf470d004245142993c1e9c"
---

<!-- generated:start -->
# Proof of Brownian motion is a Gaussian process

The record of the Lean proof of [[Brownian-Motion-Gaussian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.isGaussianProcess`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.covariance_eval_coord`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.hasLaw_multivariateGaussian`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Finset.mul_sum`, `Finset.sum_congr`, `Real.ringHom_apply`, `one_le_two`, `one_mul`, `sub_add_cancel`, `sub_eq_zero`
- Mathlib.Analysis (3): `PiLp.continuous_apply`, `PiLp.continuous_toLp`, `PiLp.ext`
- Mathlib.Basic (1): `NNReal.coe_min`
- Mathlib.Data (1): `Finset.mem_univ`
- Mathlib.LinearAlgebra (2): `Matrix.IsHermitian.ext`, `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`
- Mathlib.MeasureTheory (17): `AEMeasurable.add_const`, `AEMeasurable.map_map_of_aemeasurable`, `Measurable.of_eval`, `Measurable.sub_const`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_of_all`, `MeasureTheory.eval_integral_piLp`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_map`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_const`, `MeasureTheory.probReal_univ`, `aemeasurable_id`, `aestronglyMeasurable_id`, `measurable_pi_apply`
- Mathlib.Order (1): `min_comm`
- Mathlib.Probability (21): `ProbabilityTheory.HasGaussianLaw.congr`, `ProbabilityTheory.HasGaussianLaw.map`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.HasGaussianLaw.toLp_pi`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun.covariance_eq_zero`, `ProbabilityTheory.IsGaussian.ext`, `ProbabilityTheory.IsGaussianProcess.comp_right`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsPreBrownianReal.covariance_fun_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.covarianceBilin_apply_pi`, `ProbabilityTheory.covarianceBilin_multivariateGaussian`, `ProbabilityTheory.covarianceBilin_self_nonneg`, `ProbabilityTheory.covariance_sub_const_left`, `ProbabilityTheory.covariance_sub_const_right`, `ProbabilityTheory.iIndepFun.comp`, `ProbabilityTheory.iIndepFun.hasGaussianLaw`, `ProbabilityTheory.iIndepFun.indepFun`, `ProbabilityTheory.integral_id_multivariateGaussian'`
- Mathlib.Topology (4): `Continuous.comp'`, `ContinuousLinearMap.ext`, `continuous_apply`, `continuous_pi`

The proof also uses 223 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
