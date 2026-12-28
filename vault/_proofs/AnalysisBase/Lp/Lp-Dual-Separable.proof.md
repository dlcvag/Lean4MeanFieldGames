---
note: "Lp-Dual-Separable"
lean_digest: "sha256:2f943b8c040649cabfa440f35c2906dc024787aca529a26ddb96b767da5efede"
---

<!-- generated:start -->
# Proof of Separable dual of Lp

The record of the Lean proof of [[Lp-Dual-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.separableSpace_dual_lp`, in `AnalysisBase.Lp.Reflexive`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Lp-Duality-Finite-Measure]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Basic (2): `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (1): `ContinuousLinearMap.lpPairing_eq_integral`
- Mathlib.Order (1): `LT.lt.ne`
- Mathlib.Topology (3): `ContinuousLinearMap.ext`, `DenseRange.separableSpace`, `Function.Surjective.denseRange`

The proof also uses 86 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
