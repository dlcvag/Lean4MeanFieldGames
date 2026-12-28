---
note: "Hemicontinuity-Of-Finite-Dimensional-Continuity"
lean_digest: "sha256:d37e8b85f6ccedafe20d47df367609e7ec75a9b042fdc11f636c30b8f80f2b54"
---

<!-- generated:start -->
# Proof of Hemicontinuity from continuity on finite-dimensional subspaces

The record of the Lean proof of [[Hemicontinuity-Of-Finite-Dimensional-Continuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.isHemicontinuousOperator_of_continuousOn_finiteDim`, in `AnalysisBase.Monotone.StrictUniqueness`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Hemicontinuous-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Submodule.add_mem`, `Submodule.smul_mem`, `sub_nonneg`
- Mathlib.Basic (1): `Set.toFinite`
- Mathlib.Data (3): `Nat.cast_one`, `Set.mem_insert`, `Set.mem_insert_of_mem`
- Mathlib.LinearAlgebra (2): `FiniteDimensional.span_of_finite`, `Submodule.subset_span`
- Mathlib.Topology (7): `Continuous.add`, `Continuous.continuousOn`, `Continuous.smul`, `Continuous.sub`, `ContinuousOn.comp`, `continuous_const`, `continuous_id`

The proof also uses 104 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
