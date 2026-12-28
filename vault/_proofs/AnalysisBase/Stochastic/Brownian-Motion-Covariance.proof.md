---
note: "Brownian-Motion-Covariance"
lean_digest: "sha256:001c87ad9919944c6ff238f4702c501da3d3a692639b77c60b0085afdbdf09c2"
---

<!-- generated:start -->
# Proof of Covariance of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Covariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_inner_sub_start`, in `AnalysisBase.Stochastic.BrownianMotionMoments`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_start`, in `AnalysisBase.Stochastic.BrownianMotionMoments`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_norm_sub_start_sq`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Finset.sum_congr`, `Finset.sum_const`, `Real.ringHom_apply`, `mul_comm`, `nsmul_eq_mul`, `sub_zero`
- Mathlib.Analysis (1): `real_inner_self_eq_norm_sq`
- Mathlib.Basic (1): `NNReal.coe_min`
- Mathlib.Data (1): `Fintype.card_fin`
- Mathlib.MeasureTheory (4): `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_finsetSum`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `min_self`
- Mathlib.Probability (5): `ProbabilityTheory.HasLaw.memLp`, `ProbabilityTheory.IsPreBrownianReal.covariance_eval`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.memLp_id_gaussianReal'`

The proof also uses 92 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
