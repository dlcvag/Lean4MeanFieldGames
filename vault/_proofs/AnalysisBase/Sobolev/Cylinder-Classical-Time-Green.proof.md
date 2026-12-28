---
note: "Cylinder-Classical-Time-Green"
lean_digest: "sha256:71e245a3104c3754579a6f4c6f2fec33c888e2d6bf16a6a81fb375445dfa2bae"
---

<!-- generated:start -->
# Proof of Time Green formula for periodic C1 tests

The record of the Lean proof of [[Cylinder-Classical-Time-Green]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderGreen.green_c1`, in `AnalysisBase.Sobolev.CylinderGreen`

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
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Cylinder-AC-Time-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `zero_add`
- Mathlib.Analysis (13): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.prodMk`, `Continuous.norm`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.prodMk`, `HasFDerivAt.comp_hasDerivAt`, `contDiff_const`, `contDiff_id`, `hasDerivAt_const`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (11): `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.measurable`, `ContinuousLinearMap.memLp_of_bilin`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `measurable_subtype_coe`
- Mathlib.Order (3): `Filter.Eventually.of_forall`, `LT.lt.le`, `le_rfl`
- Mathlib.Topology (9): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 189 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
