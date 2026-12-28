---
note: "Coordinate-Signed-Integral-Exists"
lean_digest: "sha256:a593c484953394245ae074692b25ccd24d65cfe135986619e130d67c358db618"
---

<!-- generated:start -->
# Proof of Continuous functional from signed coordinate integrals

The record of the Lean proof of [[Coordinate-Signed-Integral-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.coordinate_signed_integral_exists`, in `AnalysisBase.FunctionalAnalysis.SignedRiesz`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `Finset.sum_congr`, `sum_apply`
- Mathlib.MeasureTheory (5): `Continuous.integrable_of_hasCompactSupport`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_fun_smul`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`
- Mathlib.Order (1): `Filter.Eventually.of_forall`
- Mathlib.Topology (4): `ContinuousLinearMap.ext`, `ContinuousMap.continuous`, `ContinuousMap.norm_coe_le_norm`, `HasCompactSupport.of_compactSpace`

The proof also uses 141 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
