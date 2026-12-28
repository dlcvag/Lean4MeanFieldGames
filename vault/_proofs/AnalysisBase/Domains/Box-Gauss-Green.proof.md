---
note: "Box-Gauss-Green"
lean_digest: "sha256:f5a074262a704ec609f54891fd495bef49b219a2161a53ac9aac04d29de7a8ad"
---

<!-- generated:start -->
# Proof of Gauss–Green theorem on a box

The record of the Lean proof of [[Box-Gauss-Green]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_gauss_green`, in `AnalysisBase.Domains.BoxIntegrationByParts`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (5): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousAt.clm_apply`, `DifferentiableAt.hasFDerivAt`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_empty`, `Set.mem_univ`
- Mathlib.MeasureTheory (2): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`
- Mathlib.Order (1): `LT.lt.le`
- Mathlib.Topology (6): `Continuous.continuousAt`, `ContinuousAt.comp`, `ContinuousAt.continuousWithinAt`, `continuousAt_const`, `continuousOn_finsetSum`, `continuous_apply`

The proof also uses 97 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
