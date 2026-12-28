---
note: "Box-Green-Laplacian-Flux"
lean_digest: "sha256:936f91e84cf96ad9efcb35c36739a40d2b0c060d7509c4b14c695f6df0d15aa1"
---

<!-- generated:start -->
# Proof of Green's Laplacian flux identity on a box

The record of the Lean proof of [[Box-Green-Laplacian-Flux]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.box_green_laplacian_flux`, in `AnalysisBase.Domains.BoxGreen`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (8): `ContDiffAt.clm_apply`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContinuousAt.clm_apply`, `DifferentiableAt.hasFDerivAt`, `contDiffAt_const`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_empty`, `Set.mem_univ`
- Mathlib.MeasureTheory (2): `ContinuousOn.integrableOn_Icc`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`
- Mathlib.Order (1): `LT.lt.le`
- Mathlib.Topology (3): `ContinuousAt.continuousWithinAt`, `continuousAt_const`, `continuousOn_finsetSum`

The proof also uses 122 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
