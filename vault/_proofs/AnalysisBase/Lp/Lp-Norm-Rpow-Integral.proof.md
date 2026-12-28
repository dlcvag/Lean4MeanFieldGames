---
note: "Lp-Norm-Rpow-Integral"
lean_digest: "sha256:6c2e86625cf0c9a23090f847743aa0a0c990859cbe22f8a23d906ecc831c2293"
---

<!-- generated:start -->
# Proof of Powers of $L^p$ norms as integrals

The record of the Lean proof of [[Lp-Norm-Rpow-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.eLpNorm_real_eq_integral_rpow`, in `AnalysisBase.Lp.NormRpowIntegral`
- `AnalysisBase.Lp.lp_norm_rpow_eq_integral`, in `AnalysisBase.Lp.NormRpowIntegral`
- `AnalysisBase.Lp.memLp_of_norm_rpow_integrable`, in `AnalysisBase.Lp.NormRpowIntegral`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `div_pos`, `one_div_mul_cancel`
- Mathlib.Analysis (9): `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.toReal_rpow`, `Real.norm_of_nonneg`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (3): `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_ofReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (16): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.Integrable.hasFiniteIntegral`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eq_1`, `MeasureTheory.eLpNorm'_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_eq_eLpNorm'`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.integral_eq_lintegral_of_nonneg_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.lintegral_congr`, `aemeasurable_const`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_of_lt`

The proof also uses 158 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
