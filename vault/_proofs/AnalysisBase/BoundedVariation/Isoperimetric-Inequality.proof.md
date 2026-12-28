---
note: "Isoperimetric-Inequality"
lean_digest: "sha256:8f17112d23721e8e583b9ec2eada5898ee709758c44c91e2dcd611d4801cde2d"
---

<!-- generated:start -->
# Proof of Euclidean isoperimetric inequality for bounded sets of finite perimeter

The record of the Lean proof of [[Isoperimetric-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.isoperimetric_inequality`, in `AnalysisBase.BoundedVariation.IsoperimetricInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]

## Theorems used in the proof

- [[BV-Sobolev-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `div_one`, `mul_one`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `tsub_pos_of_lt`
- Mathlib.Analysis (2): `enorm_ne_top`, `enorm_one`
- Mathlib.Basic (5): `ENNReal.div_ne_top`, `ENNReal.div_pos`, `ENNReal.toReal_div`, `ENNReal.toReal_natCast`, `ENNReal.toReal_sub_of_le`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (6): `Bornology.IsBounded.measure_lt_top`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.eLpNorm_indicator_const`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_univ`, `MeasureTheory.integrable_indicator_iff`
- Mathlib.Order (2): `LT.lt.ne`, `LT.lt.ne'`

The proof also uses 264 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
