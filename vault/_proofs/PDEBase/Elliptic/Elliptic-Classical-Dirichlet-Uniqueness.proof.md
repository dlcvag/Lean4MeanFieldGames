---
note: "Elliptic-Classical-Dirichlet-Uniqueness"
lean_digest: "sha256:ffeef86a0ff87a3063a73e9656e1ddcc0cb4f3ea4bfdc4f06c0ca02f2cedf2e1"
---

<!-- generated:start -->
# Proof of Uniqueness for the classical elliptic Dirichlet problem

The record of the Lean proof of [[Elliptic-Classical-Dirichlet-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.classical_dirichlet_uniqueness`, in `PDEBase.Elliptic.WeakMaximumPrinciple`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Elliptic-Weak-Maximum-Principle-Nonnegative-Zeroth-Order]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (6): `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffOn.contDiffAt`, `ContDiffOn.sub`, `Filter.EventuallyEq.fderiv_eq`, `fderiv_sub`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (4): `Eq.ge`, `Eq.le`, `Filter.eventually_of_mem`, `max_self`
- Mathlib.Topology (2): `ContinuousOn.sub`, `IsOpen.mem_nhds`

The proof also uses 199 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
