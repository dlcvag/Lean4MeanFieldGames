---
note: "Wave-Duhamel-Initial-Value-1D"
lean_digest: "sha256:da3fff38a625c01d0beff50f86f40416a4fa56caec3c881389efe3407b1c444b"
---

<!-- generated:start -->
# Proof of Zero initial displacement for the 1D wave Duhamel formula

The record of the Lean proof of [[Wave-Duhamel-Initial-Value-1D]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveDuhamel_tendsto`, in `PDEBase.Hyperbolic.WaveDuhamel`

## Prerequisites

### Used in the statement

- [[Wave-Duhamel-Formula-1D]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Wave-Duhamel-Regularity-1D]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `sub_neg_eq_add`, `zero_div`, `zero_sub`
- Mathlib.Analysis (1): `ContDiffOn.continuousOn`
- Mathlib.MeasureTheory (1): `intervalIntegral.integral_same`
- Mathlib.Order (4): `Filter.Tendsto.mono_left`, `LT.lt.le`, `Set.mem_Ici`, `le_rfl`
- Mathlib.Topology (3): `ContinuousOn.continuousWithinAt`, `ContinuousWithinAt.tendsto`, `nhdsWithin_mono`

The proof also uses 63 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
