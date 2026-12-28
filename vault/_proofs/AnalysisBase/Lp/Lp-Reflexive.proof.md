---
note: "Lp-Reflexive"
lean_digest: "sha256:f30c3b0fdac1495f816a9eab482acc16f1f87b03ce7f1e73e8dd93b89aad8cec"
---

<!-- generated:start -->
# Proof of Reflexivity of Lp

The record of the Lean proof of [[Lp-Reflexive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.reflexive_lp`, in `AnalysisBase.Lp.Reflexive`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Lp-Duality-Finite-Measure]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Basic (2): `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (2): `ContinuousLinearMap.lpPairing_eq_integral`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `LT.lt.ne`, `Ne.lt_top`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 117 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
