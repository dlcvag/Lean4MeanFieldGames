---
note: "Torus-Average-Convolution-Identification"
lean_digest: "sha256:7644c61d1201171a74fc5c56473e49e104b6c259fccbb810fa346df291f532e3"
---

<!-- generated:start -->
# Proof of Integrability of the torus convolution integrand

The record of the Lean proof of [[Torus-Average-Convolution-Identification]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusDensity.integrable_convolution_prod`, in `AnalysisBase.Sobolev.TorusDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `sub_eq_add_neg`
- Mathlib.Analysis (2): `Continuous.norm`, `norm_mul`
- Mathlib.MeasureTheory (18): `Continuous.integrable_of_hasCompactSupport`, `Continuous.stronglyMeasurable`, `Measurable.sub`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.comp_measurable`, `MeasureTheory.StronglyMeasurable.mul`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_const_mul`, `MeasureTheory.measurePreserving_add_right`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (1): `Filter.Eventually.of_forall`
- Mathlib.Topology (1): `HasCompactSupport.of_compactSpace`

The proof also uses 143 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
