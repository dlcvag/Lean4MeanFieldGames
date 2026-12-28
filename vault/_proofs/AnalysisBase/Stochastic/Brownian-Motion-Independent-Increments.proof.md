---
note: "Brownian-Motion-Independent-Increments"
lean_digest: "sha256:92f3bd2e7bb8a8050f621de16da8db9cc11e10ab64afeddc7bf0eb366d284f50"
---

<!-- generated:start -->
# Proof of Brownian motion has independent increments

The record of the Lean proof of [[Brownian-Motion-Independent-Increments]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.hasIndepIncrements`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.iIndepFun_eval_increments`, in `AnalysisBase.Stochastic.BrownianMotionGaussian`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]
- [[Brownian-Motion-Gaussian]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Fin.coe_sub_one`, `add_tsub_cancel_right`, `add_zero`, `sub_add_cancel`, `sub_self`
- Mathlib.Analysis (3): `PiLp.continuousLinearEquiv_apply`, `PiLp.ext`, `WithLp.measurable_toLp`
- Mathlib.Basic (1): `NNReal.coe_le_coe`
- Mathlib.Data (5): `Fin.castSucc_le_succ`, `Fin.cons_one`, `Fin.cons_succ`, `Fin.cons_zero`, `Fin.succ_le_castSucc_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (4): `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_of_all`, `MeasureTheory.memLp_const`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `Fin.monotone_iff_le_succ`, `LE.le.trans`, `lt_or_gt_of_ne`, `min_eq_left`
- Mathlib.Probability (12): `ProbabilityTheory.HasGaussianLaw.congr`, `ProbabilityTheory.HasGaussianLaw.iIndepFun_of_covariance_eval`, `ProbabilityTheory.HasGaussianLaw.map`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_eval`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_increments`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.covariance_comm`, `ProbabilityTheory.covariance_fun_sub_left`, `ProbabilityTheory.covariance_fun_sub_right`, `ProbabilityTheory.iIndepFun.comp`, `ProbabilityTheory.iIndepFun_congr`

The proof also uses 157 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
