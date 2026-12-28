---
note: "Potential-Finite-State-Total-Hamiltonian-Conservation"
lean_digest: "sha256:ccfb5e811d6bd578f66209a10dc06a5a95dea3966ea1259341ffc43d63184faa"
---

<!-- generated:start -->
# Proof of Conservation of the total Hamiltonian in potential finite-state MFGs

The record of the Lean proof of [[Potential-Finite-State-Total-Hamiltonian-Conservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.totalHamiltonian_eq_initial`, in `MFG.Potential.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Continuous-Time-Finite-State-MFG-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Potential-Finite-State-Total-Hamiltonian-Deriv-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Finset.sum_congr`
- Mathlib.Analysis (5): `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.mono`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `convex_Icc`, `monotoneOn_of_hasDerivWithinAt_nonneg`
- Mathlib.Order (2): `le_antisymm`, `le_rfl`
- Mathlib.Topology (1): `interior_subset`

The proof also uses 83 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
