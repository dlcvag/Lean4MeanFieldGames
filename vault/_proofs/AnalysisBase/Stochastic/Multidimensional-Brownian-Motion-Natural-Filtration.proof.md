---
note: "Multidimensional-Brownian-Motion-Natural-Filtration"
lean_digest: "sha256:cb3fa3ac96d26f0fb49f4d538cb8f10537473f532d20767ead98f0989319ea15"
---

<!-- generated:start -->
# Proof of The increments of n-dimensional Brownian motion are independent of its past

The record of the Lean proof of [[Multidimensional-Brownian-Motion-Natural-Filtration]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.indep_sub_natural`, in `AnalysisBase.Stochastic.BrownianMotionMartingale`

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
- [[Brownian-Motion-Gaussian]]
- [[Brownian-Motion-Mean]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_congr`, `Finset.sum_eq_zero`, `Real.ringHom_apply`, `add_tsub_cancel_of_le`, `le_self_add`, `neg_zero`, `smul_sub`, `sub_self`, `zero_add`
- Mathlib.Basic (1): `NNReal.coe_le_coe`
- Mathlib.MeasureTheory (8): `AEMeasurable.sub`, `Measurable.comap_le`, `Measurable.comp`, `MeasureTheory.MemLp.eval_piLp`, `MeasureTheory.MemLp.mul_const`, `MeasureTheory.MemLp.sub`, `comap_measurable`, `measurable_pi_apply`
- Mathlib.Order (3): `Eq.le`, `LE.le.trans`, `min_eq_right`
- Mathlib.Probability (10): `MeasureTheory.Filtration.natural_eq_comap`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.IsGaussianProcess.aemeasurable`, `ProbabilityTheory.IsGaussianProcess.indepFun_of_covariance_inner`, `ProbabilityTheory.IsGaussianProcess.of_isGaussianProcess`, `ProbabilityTheory.covariance_fun_sub_left`, `ProbabilityTheory.covariance_fun_sum_fun_sum`, `ProbabilityTheory.covariance_mul_const_left`, `ProbabilityTheory.covariance_mul_const_right`, `ProbabilityTheory.indep_of_indep_of_le`
- Mathlib.Topology (2): `Continuous.fun_sub`, `continuous_apply`

The proof also uses 165 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
