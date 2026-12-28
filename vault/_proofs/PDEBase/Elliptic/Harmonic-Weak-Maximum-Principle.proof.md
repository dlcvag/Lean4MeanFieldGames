---
note: "Harmonic-Weak-Maximum-Principle"
lean_digest: "sha256:b34876c4e7297aaee5462c4891c58b2e5c7b97b19a8002e957a496fdcf5996bd"
---

<!-- generated:start -->
# Proof of Weak maximum principle for harmonic functions

The record of the Lean proof of [[Harmonic-Weak-Maximum-Principle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.harmonic_weak_maximum_principle`, in `PDEBase.Elliptic.HarmonicMaximum`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Elliptic-Weak-Maximum-Principle]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_ite_eq`, `add_zero`, `ite_mul`, `neg_zero`, `one_mul`, `one_pos`, `sq`
- Mathlib.Analysis (4): `EuclideanSpace.basisFun_apply`, `InnerProductSpace.HarmonicOnNhd.contDiffOn`, `InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis`, `iteratedFDeriv_two_apply`
- Mathlib.Data (3): `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Topology (2): `Filter.Eventually.self_of_nhds`, `continuousOn_const`

The proof also uses 153 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
