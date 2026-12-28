---
note: "Lp-Norm-Distribution-Function"
lean_digest: "sha256:bf9e689292db2e5829ae6bca8771d130518ca2c2337364b22fb4f2cf89694efb"
---

<!-- generated:start -->
# Proof of Layer-Cake Representation of the $L^p$ Norm

The record of the Lean proof of [[Lp-Norm-Distribution-Function]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lp_norm_distribution_function`, in `AnalysisBase.Lp.Marcinkiewicz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `inv_mul_cancel₀`, `one_div`
- Mathlib.Analysis (6): `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (3): `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_ofReal`
- Mathlib.MeasureTheory (4): `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.lintegral_congr`
- Mathlib.Order (4): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `not_le`

The proof also uses 56 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
