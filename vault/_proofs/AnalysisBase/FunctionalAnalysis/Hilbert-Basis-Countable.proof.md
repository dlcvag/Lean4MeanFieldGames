---
note: "Hilbert-Basis-Countable"
lean_digest: "sha256:15432661c3dbab7ab76c90cbde191a1d1982ab2707b2a305c449befadf086c64"
---

<!-- generated:start -->
# Proof of Existence of a countable orthonormal basis in a separable Hilbert space

The record of the Lean proof of [[Hilbert-Basis-Countable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_countable_orthonormal_basis`, in `AnalysisBase.FunctionalAnalysis.HilbertBasisCountable`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `map_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `neg_neg_of_pos`, `sub_eq_zero_of_eq`, `sub_zero`
- Mathlib.Analysis (7): `HilbertBasis.dense_span`, `HilbertBasis.orthonormal`, `Orthonormal.comp`, `dist_eq_norm`, `exists_hilbertBasis`, `norm_nonneg`, `norm_sub_sq`
- Mathlib.Basic (1): `Countable.exists_injective_nat`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.MapsTo.countable_of_injOn`, `Set.ext`
- Mathlib.Logic (2): `Equiv.injective`, `Equiv.symm_apply_apply`
- Mathlib.Order (2): `lt_of_not_ge`, `not_lt`
- Mathlib.Topology (4): `Dense.exists_dist_lt`, `TopologicalSpace.exists_countable_dense`, `dist_comm`, `dist_triangle`

The proof also uses 226 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
