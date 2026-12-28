---
note: "Conjugate-Integral"
lean_digest: "sha256:ae7834c1592b4f7001305ed663ac60948185c64514b2c961ec4b7d69ef9760b6"
---

<!-- generated:start -->
# Proof of Fenchel conjugate of an integral functional on L^p

The record of the Lean proof of [[Conjugate-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_integral`, in `AnalysisBase.Convex.IntegralConjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Extended-Integral]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `le_abs_self`
- Mathlib.Analysis (1): `Real.enorm_eq_ofReal_abs`
- Mathlib.Basic (1): `ENNReal.ofReal_le_ofReal`
- Mathlib.Data (1): `EReal.coe_sub`
- Mathlib.MeasureTheory (4): `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Integrable.neg`, `MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part`, `MeasureTheory.lintegral_mono`
- Mathlib.Order (2): `LE.le.trans_lt`, `LT.lt.ne`

The proof also uses 97 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
