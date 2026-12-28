---
note: "Wave-Half-Line-Integrable"
lean_digest: "sha256:69eef6d2fa5a993406958baecbe89262e95420ca1872dab59d14a17e46a6aadf"
---

<!-- generated:start -->
# Proof of Interval integrability for the half-line wave formula

The record of the Lean proof of [[Wave-Half-Line-Integrable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveHalfLine_intervalIntegrable`, in `PDEBase.Hyperbolic.WaveHalfLine`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `ContinuousOn.intervalIntegrable`
- Mathlib.Order (3): `Set.uIcc_of_le`, `le_of_not_gt`, `le_trans`
- Mathlib.Topology (1): `ContinuousOn.mono`

The proof also uses 114 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
