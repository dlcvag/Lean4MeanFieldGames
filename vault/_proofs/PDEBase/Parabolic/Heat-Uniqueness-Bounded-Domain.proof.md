---
note: "Heat-Uniqueness-Bounded-Domain"
lean_digest: "sha256:d911310fc1af07ebb90e80150593d787a33851bee703e176e703235e7fe78244"
---

<!-- generated:start -->
# Proof of Uniqueness for the heat equation on bounded domains

The record of the Lean proof of [[Heat-Uniqueness-Bounded-Domain]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.heat_uniqueness_bounded`, in `PDEBase.Parabolic.HeatUniqueness`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Parabolic-Classical-Comparison]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `add_zero`, `ite_mul`, `one_mul`, `sq`, `zero_lt_one`
- Mathlib.Order (3): `le_antisymm`, `le_refl`, `le_rfl`
- Mathlib.Topology (1): `continuousOn_const`

The proof also uses 122 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
