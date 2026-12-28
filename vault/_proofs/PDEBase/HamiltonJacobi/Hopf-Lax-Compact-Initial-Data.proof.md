---
note: "Hopf-Lax-Compact-Initial-Data"
lean_digest: "sha256:d275bac1d812327eb1f7847cee51fe1cfb2bbfc3b09893408546eb0af9c0abfc"
---

<!-- generated:start -->
# Proof of The Hopf–Lax formula for an initial datum infinite off a compact set (formula only)

The record of the Lean proof of [[Hopf-Lax-Compact-Initial-Data]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.hopfLax_compact_isLeast`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`
- `PDEBase.HamiltonJacobi.hopfLax_compact_eq_iInf_withTop`, in `PDEBase.HamiltonJacobi.HopfLaxEnvelope`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `add_top`
- Mathlib.Analysis (1): `ConvexOn.continuousOn`
- Mathlib.Order (8): `IsLeast.csInf_eq`, `LE.le.trans`, `WithTop.coe_le_coe`, `ciInf_le`, `le_antisymm`, `le_ciInf`, `le_rfl`, `le_top`
- Mathlib.Topology (11): `Continuous.comp`, `Continuous.const_smul`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `ContinuousOn.add`, `IsCompact.exists_isMinOn`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `isOpen_univ`

The proof also uses 123 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
