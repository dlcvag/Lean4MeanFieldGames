---
note: "Lyapunov-Inequality"
lean_digest: "sha256:da0d48f4c8351ca86f0e65da9d7d1bc4f8b09d863365133886ca192b2598fa95"
---

<!-- generated:start -->
# Proof of Lyapunov's interpolation inequality

The record of the Lean proof of [[Lyapunov-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.eLpNorm_lyapunov`, in `AnalysisBase.Lp.Lyapunov`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `add_zero`, `div_eq_mul_inv`, `inv_inj`, `mul_one`, `one_mul`, `sub_add_cancel`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (3): `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.rpow_zero`
- Mathlib.Basic (6): `ENNReal.div_mul_cancel`, `ENNReal.inv_div`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`
- Mathlib.MeasureTheory (6): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.pow_const`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.eLpNorm_enorm`, `MeasureTheory.eLpNorm_enorm_rpow`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal`
- Mathlib.Order (3): `LE.le.eq_or_lt`, `LT.lt.le`, `LT.lt.ne'`

The proof also uses 87 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
