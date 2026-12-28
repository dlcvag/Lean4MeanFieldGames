---
note: "Trace-Product-Square-Dimension-Bound"
lean_digest: "sha256:0e115ddd13dfd271f530f21ba4f429efff69b82b1712a69a355c1fdfc6b40bdf"
---

<!-- generated:start -->
# Proof of Trace of a product with a positive semidefinite matrix is controlled by the trace of its square

The record of the Lean proof of [[Trace-Product-Square-Dimension-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.trace_mul_sq_ge_sq_trace_div_d`, in `AnalysisBase.Convex.TraceSquareInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_le_sum`, `Unitary.star_mul_self_of_mem`, `ite_mul`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `sq_nonneg`, `sq_sum_le_card_mul_sum_sq`
- Mathlib.Analysis (2): `Matrix.IsHermitian.spectral_theorem`, `Matrix.PosSemidef.eigenvalues_nonneg`
- Mathlib.Data (6): `Finset.mem_univ`, `Fintype.card_fin`, `Matrix.diagonal_mul`, `Matrix.mul_assoc`, `Matrix.transpose_mul`, `Nat.cast_nonneg`
- Mathlib.LinearAlgebra (7): `Matrix.IsSymm.apply`, `Matrix.IsSymm.eq`, `Matrix.PosSemidef.isHermitian`, `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.star_eq_conjTranspose`, `Matrix.trace_mul_comm`, `Matrix.transpose_transpose`
- Mathlib.Order (1): `le_trans`

The proof also uses 149 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
