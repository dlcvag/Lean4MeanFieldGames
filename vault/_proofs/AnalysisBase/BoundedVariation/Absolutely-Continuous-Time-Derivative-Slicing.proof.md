---
note: "Absolutely-Continuous-Time-Derivative-Slicing"
lean_digest: "sha256:8f1357918ee41c88a8b880d7ebe76d89e4aae7b1dd1eb72441741900514470f4"
---

<!-- generated:start -->
# Proof of Slicing an absolutely continuous time derivative

The record of the Lean proof of [[Absolutely-Continuous-Time-Derivative-Slicing]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.time_density_slicing`, in `AnalysisBase.BoundedVariation.Sectional`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `zero_apply`
- Mathlib.MeasureTheory (24): `Measurable.comp`, `Measurable.enorm`, `Measurable.indicator`, `Measurable.lintegral_prod_left'`, `Measurable.stronglyMeasurable`, `MeasurableSet.prod`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.StronglyMeasurable.integral_prod_left'`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.VectorMeasure.variation.congr_simp`, `MeasureTheory.VectorMeasure.variation_zero`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.withDensity_apply`, `MeasureTheory.withDensityᵥ_apply`, `measurableSet_integrable`, `measurable_swap`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`

The proof also uses 121 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
