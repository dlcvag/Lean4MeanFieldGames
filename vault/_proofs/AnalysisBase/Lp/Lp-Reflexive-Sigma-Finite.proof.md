---
note: "Lp-Reflexive-Sigma-Finite"
lean_digest: "sha256:3bdf27f69347fb9407862cb488d6b3b57d4e5274d9a897114dd036c2131eb00d"
---

<!-- generated:start -->
# Proof of Reflexivity of Lp on sigma-finite measure spaces

The record of the Lean proof of [[Lp-Reflexive-Sigma-Finite]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.reflexive_lp_of_sigmaFinite`, in `AnalysisBase.Lp.DualitySigmaFinite`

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

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `mul_comm`
- Mathlib.Analysis (1): `NormedSpace.dual_def`
- Mathlib.Basic (2): `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.one_le`
- Mathlib.MeasureTheory (2): `ContinuousLinearMap.lpPairing_eq_integral`, `MeasureTheory.integral_congr_ae`
- Mathlib.Order (2): `Filter.univ_mem'`, `LT.lt.ne`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 98 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
