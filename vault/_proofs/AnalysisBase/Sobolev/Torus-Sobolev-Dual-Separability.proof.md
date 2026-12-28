---
note: "Torus-Sobolev-Dual-Separability"
lean_digest: "sha256:c8002083be6fa34a1e9ee2d7910963f6d64f1499a0827499df8b9721f2315e7e"
---

<!-- generated:start -->
# Proof of Separability of the dual of the torus Sobolev space

The record of the Lean proof of [[Torus-Sobolev-Dual-Separability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Torus.separableSpace_dual`, in `AnalysisBase.Sobolev.Torus`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Lp-Dual-Separable]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `sum_apply`
- Mathlib.Analysis (1): `exists_extension_norm_eq`
- Mathlib.MeasureTheory (1): `MeasureTheory.isSeparable_of_sigmaFinite`
- Mathlib.Topology (8): `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.surjective`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.precomp_apply`, `ContinuousLinearMap.single_apply`, `ContinuousLinearMap.sum_comp_single`, `DenseRange.separableSpace`, `Function.Surjective.denseRange`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
