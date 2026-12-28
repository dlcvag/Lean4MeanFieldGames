---
note: "ProbSimplex-Compact-And-Convex"
lean_digest: "sha256:6a22592b035f08470c6b63c6fe2e0fa01d7548054a4240c06946ad6caa206876"
---

<!-- generated:start -->
# Proof of Compactness and convexity of the finite-state probability simplex

The record of the Lean proof of [[ProbSimplex-Compact-And-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.FiniteState.isCompact_and_convex_probSimplex`, in `MFG.FiniteState.Kolmogorov`

## Prerequisites

### Used in the statement

- [[Finite-State-Probability-Simplex]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `add_nonneg`, `mul_nonneg`, `mul_one`
- Mathlib.Data (2): `Finset.mem_univ`, `Set.ext`
- Mathlib.Topology (9): `IsClosed.inter`, `IsCompact.of_isClosed_subset`, `continuous_apply`, `continuous_const`, `continuous_finsetSum`, `isClosed_eq`, `isClosed_iInter`, `isClosed_le`, `isCompact_univ_pi`

The proof also uses 72 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
