---
note: "Kolmogorov-Mass-Conservation"
lean_digest: "sha256:3f84ae0ac6b56088895c27b49ca8cbcf30faa305ee8a299e9ae3bc739c326128"
---

<!-- generated:start -->
# Proof of Mass conservation for the finite-state Kolmogorov equation

The record of the Lean proof of [[Kolmogorov-Mass-Conservation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.kolmogorov_sum_eq_initial`, in `MFG.FiniteState.Kolmogorov`

## Prerequisites

### Used in the statement

- [[Finite-State-Kolmogorov-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `Finset.mul_sum`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`
- Mathlib.Analysis (6): `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.fun_sum`, `HasDerivWithinAt.mono`, `antitoneOn_of_hasDerivWithinAt_nonpos`, `convex_Icc`, `monotoneOn_of_hasDerivWithinAt_nonneg`
- Mathlib.Order (2): `le_antisymm`, `le_rfl`
- Mathlib.Topology (1): `interior_subset`

The proof also uses 73 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
