---
note: "Brownian-Motion-Mean"
lean_digest: "sha256:d22fae085b75c328de8c163525015800a0b0e8aa0b16a14323a9804a5d821636"
---

<!-- generated:start -->
# Proof of Mean of Brownian motion

The record of the Lean proof of [[Brownian-Motion-Mean]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.memLp_eval`, in `AnalysisBase.Stochastic.BrownianMotionMoments`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.integrable_eval`, in `AnalysisBase.Stochastic.BrownianMotionMoments`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_eval`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Brownian-Motion-Start]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `neg_eq_zero`, `one_mul`, `sub_add_cancel`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `PiLp.ext`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (10): `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.of_eval_piLp`, `MeasureTheory.eval_integral_piLp`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_piLp_iff`, `MeasureTheory.integral_const`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.probReal_univ`
- Mathlib.Probability (4): `ProbabilityTheory.HasLaw.memLp`, `ProbabilityTheory.IsPreBrownianReal.hasLaw_eval`, `ProbabilityTheory.IsPreBrownianReal.integral_eval`, `ProbabilityTheory.memLp_id_gaussianReal'`

The proof also uses 138 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
