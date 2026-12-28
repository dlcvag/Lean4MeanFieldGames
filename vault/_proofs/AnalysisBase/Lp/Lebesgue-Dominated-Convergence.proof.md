---
note: "Lebesgue-Dominated-Convergence"
lean_digest: "sha256:f8f15af33cf2eb59fbced8c8ea80bfaa52c6240e1e0de88e67302d3abc1c1b0c"
---

<!-- generated:start -->
# Proof of Lebesgue dominated convergence theorem in $L^1$

The record of the Lean proof of [[Lebesgue-Dominated-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lebesgue_dominated_convergence`, in `AnalysisBase.Lp.ConvergenceTheorems`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `Real.norm_eq_abs`, `ofReal_norm`
- Mathlib.MeasureTheory (7): `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.hasFiniteIntegral_of_dominated_convergence`, `MeasureTheory.lintegral_congr`, `MeasureTheory.tendsto_lintegral_norm_of_dominated_convergence`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (3): `Filter.Tendsto.congr`, `Filter.mp_mem`, `Filter.univ_mem'`

The proof also uses 56 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
