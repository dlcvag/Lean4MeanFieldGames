---
note: "Cube-Torus-Periodic-Round-Trip"
lean_digest: "sha256:d60d4e2138fde2711a17346962b81bccef6d48ece2591fbfd9fa53c398382015"
---

<!-- generated:start -->
# Proof of Cube-to-torus transfer followed by quotient pullback recovers periodic functions

The record of the Lean proof of [[Cube-Torus-Periodic-Round-Trip]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.cubeToTorus_lift`, in `AnalysisBase.Domains.CubeTorus`

## Prerequisites

### Used in the statement

- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cube-To-Torus-Transfer]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `mul_one`, `neg_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `PiLp.ext`
- Mathlib.Data (2): `Nat.cast_zero`, `zsmul_eq_mul`
- Mathlib.MeasureTheory (1): `MeasurableEquiv.symm_apply_apply`
- Mathlib.Topology (2): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`

The proof also uses 128 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
