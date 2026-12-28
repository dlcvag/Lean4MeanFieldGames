---
note: "Interval-Sobolev-Completeness"
lean_digest: "sha256:2e6a2b1b369d4bacde876dc7504cf063412d8d9901ab86f01fb7106e34b9a131"
---

<!-- generated:start -->
# Proof of Completeness of the interval Sobolev space W^{1,p}(I)

The record of the Lean proof of [[Interval-Sobolev-Completeness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Interval.weakDerivGraph_isClosed`, in `AnalysisBase.Sobolev.IntervalBanach`
- `AnalysisBase.Sobolev.Interval.w1p_complete`, in `AnalysisBase.Sobolev.IntervalBanach`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Interval-Sobolev-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Submodule.coe_iInf`
- Mathlib.Analysis (3): `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `HasCompactSupport.deriv`
- Mathlib.Topology (2): `ContinuousLinearMap.isClosed_ker`, `isClosed_iInter`

The proof also uses 71 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
