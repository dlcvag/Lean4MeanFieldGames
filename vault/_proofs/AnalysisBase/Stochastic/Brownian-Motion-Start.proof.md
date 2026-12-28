---
note: "Brownian-Motion-Start"
lean_digest: "sha256:49515a110cfc28703a3786d424c4d8eaabbac4cbaf392da92e3e4e9cb11355a4"
---

<!-- generated:start -->
# Proof of Brownian motion starts at its starting point

The record of the Lean proof of [[Brownian-Motion-Start]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.isProbabilityMeasure`, in `AnalysisBase.Stochastic.BrownianMotion`
- `AnalysisBase.Stochastic.IsPreBrownianMotion.ae_eq_start`, in `AnalysisBase.Stochastic.BrownianMotion`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `sub_eq_zero`
- Mathlib.Analysis (1): `PiLp.ext`
- Mathlib.MeasureTheory (1): `MeasureTheory.ae_all_iff`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Probability (2): `ProbabilityTheory.IsPreBrownianReal.eval_zero_ae_eq_zero`, `ProbabilityTheory.iIndep.isProbabilityMeasure`

The proof also uses 22 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
