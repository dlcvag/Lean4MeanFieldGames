---
note: "Cylinder-Test-Multiplier"
lean_digest: "sha256:351165fa345e5ff76f73f7dc4c7d4275fd26d659bea6dffbccbcb065b45158d5"
---

<!-- generated:start -->
# Proof of The weak product rule for a periodic cylinder test

The record of the Lean proof of [[Cylinder-Test-Multiplier]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_test_multiplier`, in `AnalysisBase.Sobolev.CylinderDensity`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_apply`, `mul_add`, `mul_comm`, `neg_eq_zero`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (3): `ContDiff.differentiable`, `ContDiff.mul`, `fderiv_fun_mul`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `le_rfl`

The proof also uses 204 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
