---
note: "Cylinder-Weak-Derivative-Zero-On-Zero-Set"
lean_digest: "sha256:6d347547a3840fa0bec7abee7b85db1acf0a98b5a3a200dec6aba359af31318c"
---

<!-- generated:start -->
# Proof of Cylinder weak derivatives vanish almost everywhere on the zero level set

The record of the Lean proof of [[Cylinder-Weak-Derivative-Zero-On-Zero-Set]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_weak_derivative_zero_on_zero_set`, in `AnalysisBase.Sobolev.CylinderLattice`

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

- [[Cylinder-Space-Positive-Part]]
- [[Cylinder-Time-Positive-Part]]
- [[Cylinder-Weak-Space-Derivative-Unique]]
- [[Cylinder-Weak-Time-Derivative-Unique]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `add_mul`, `max_zero_sub_max_neg_zero_eq_self`, `neg_mul`, `sub_eq_add_neg`, `sub_self`
- Mathlib.MeasureTheory (10): `ContinuousLinearMap.memLp_of_bilin`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.neg`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (7): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`

The proof also uses 134 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
