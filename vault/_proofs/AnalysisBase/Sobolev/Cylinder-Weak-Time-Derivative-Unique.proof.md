---
note: "Cylinder-Weak-Time-Derivative-Unique"
lean_digest: "sha256:8ec25bcf00493b4c1280c735bfa9364d8a877539e067cd106d1210e3a968040f"
---

<!-- generated:start -->
# Proof of Uniqueness of weak time derivatives on the cylinder

The record of the Lean proof of [[Cylinder-Weak-Time-Derivative-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.Cylinder.HasWeakTimeDeriv.unique`, in `AnalysisBase.Sobolev.Cylinder`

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
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cylinder-Fundamental-Lemma]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `sub_mul`, `sub_self`
- Mathlib.MeasureTheory (7): `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.sub_ae_eq_zero`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `le_rfl`

The proof also uses 85 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
