---
note: "Wave-Half-Line-Boundary"
lean_digest: "sha256:1ea6e9651dec1779a3f65885b356734e0f2b76fc92a9258f6f723bc795f5b5ae"
---

<!-- generated:start -->
# Proof of Dirichlet boundary condition for the half-line wave formula

The record of the Lean proof of [[Wave-Half-Line-Boundary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveHalfLine_boundary`, in `PDEBase.Hyperbolic.WaveHalfLine`

## Prerequisites

### Used in the statement

- [[Wave-Half-Line-Formula]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Wave-Half-Line-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `add_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`
- Mathlib.Analysis (1): `ContDiffOn.continuousOn`
- Mathlib.MeasureTheory (1): `intervalIntegral.integral_same`
- Mathlib.Order (5): `Filter.Tendsto.mono_left`, `LT.lt.le`, `Set.mem_Ici`, `le_antisymm`, `le_rfl`
- Mathlib.Topology (3): `ContinuousOn.continuousWithinAt`, `ContinuousWithinAt.tendsto`, `nhdsWithin_mono`

The proof also uses 76 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
