---
note: "Wave-Half-Line-Initial-Value"
lean_digest: "sha256:b5677925fe8374764c79a9d43b5e387596979ffc44c741428001b49f602d1f37"
---

<!-- generated:start -->
# Proof of Initial displacement for the half-line wave formula

The record of the Lean proof of [[Wave-Half-Line-Initial-Value]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveHalfLine_tendsto`, in `PDEBase.Hyperbolic.WaveHalfLine`

## Prerequisites

### Used in the statement

- [[Wave-Half-Line-Formula]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Wave-Half-Line-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `add_zero`, `mul_div_cancel_left₀`, `sub_zero`, `two_mul`, `zero_div`
- Mathlib.Analysis (1): `ContDiffOn.continuousOn`
- Mathlib.MeasureTheory (1): `intervalIntegral.integral_same`
- Mathlib.Order (4): `Filter.Tendsto.mono_left`, `LT.lt.le`, `Set.mem_Ici`, `le_rfl`
- Mathlib.Topology (3): `ContinuousOn.continuousWithinAt`, `ContinuousWithinAt.tendsto`, `nhdsWithin_mono`

The proof also uses 89 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
