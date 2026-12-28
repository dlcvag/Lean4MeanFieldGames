---
note: "Flow-Invariant-Measure-Integral-Characterization"
lean_digest: "sha256:71297d016f5dc7605b8dcf6c04d100e3a5832fba0d3a090dfdcc5f1c18511fbf"
---

<!-- generated:start -->
# Proof of Flow invariance tested on bounded continuous functions

The record of the Lean proof of [[Flow-Invariant-Measure-Integral-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.isFlowInvariant_iff_integral`, in `PDEBase.Control.MatherMeasures`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Phase-Space]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Flow-Invariant-Measure]]
- [[Mathlib-Integral]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Euler-Lagrange-Flow-Continuous]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.MeasureTheory (13): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableEquiv.measurable`, `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`, `MeasureTheory.integral_map`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Topology (7): `BoundedContinuousFunction.continuous`, `Continuous.comp`, `Continuous.prodMk`, `continuous_fst`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`

The proof also uses 119 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
