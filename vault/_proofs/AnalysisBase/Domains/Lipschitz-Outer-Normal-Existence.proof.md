---
note: "Lipschitz-Outer-Normal-Existence"
lean_digest: "sha256:e8fce2e87c3c86c52d12fbddfd9db348e76c68cf7029380fb720497eab3b124e"
---

<!-- generated:start -->
# Proof of Existence of the outer unit normal of a bounded Lipschitz domain

The record of the Lean proof of [[Lipschitz-Outer-Normal-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.exists_isOuterUnitNormal_of_lipschitz`, in `AnalysisBase.Domains.OuterNormal`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Outer-Unit-Normal]]

### Used only in the proof

- [[Notation]]
- [[Lipschitz-Outward-Normal-Definition]]

## Theorems used in the proof

- [[Lipschitz-Domain-Outward-Normal]]
- [[Lipschitz-Domain-Gauss-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Finset.sum_congr`, `Real.ringHom_apply`, `mul_comm`
- Mathlib.Analysis (2): `ContDiff.comp`, `ContinuousLinearMap.contDiff`
- Mathlib.MeasureTheory (2): `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_finsetSum`
- Mathlib.Order (1): `Filter.Eventually.of_forall`

The proof also uses 109 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
