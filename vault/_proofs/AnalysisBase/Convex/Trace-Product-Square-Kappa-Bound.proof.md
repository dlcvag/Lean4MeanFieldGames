---
note: "Trace-Product-Square-Kappa-Bound"
lean_digest: "sha256:ee2b7f0fe1c7cb80eadb15645006c1959bc89b501ca955b9caaea83a11527fab"
---

<!-- generated:start -->
# Proof of Lower bound on the trace of (KR)^2 when K dominates a multiple of the identity

The record of the Lean proof of [[Trace-Product-Square-Kappa-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.trace_mul_sq_ge_kappa_sq`, in `AnalysisBase.Convex.TraceSquareInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_le_sum`, `Unitary.mul_star_self_of_mem`, `ite_mul`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `one_mul`, `one_pow`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (5): `EuclideanSpace.inner_eq_star_dotProduct`, `Matrix.IsHermitian.mulVec_eigenvectorBasis`, `Matrix.IsHermitian.spectral_theorem`, `OrthonormalBasis.orthonormal`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (13): `Finset.mem_univ`, `Matrix.mul_assoc`, `Matrix.mul_one`, `Matrix.one_apply_eq`, `Matrix.one_apply_ne`, `Matrix.one_mulVec`, `Matrix.smul_mulVec`, `Matrix.sub_mulVec`, `Matrix.transpose_mul`, `Nat.cast_one`, `Nat.cast_zero`, `dotProduct_smul`, `dotProduct_sub`
- Mathlib.LinearAlgebra (10): `Matrix.IsHermitian.add`, `Matrix.IsSymm.apply`, `Matrix.IsSymm.eq`, `Matrix.PosSemidef.dotProduct_mulVec_nonneg`, `Matrix.PosSemidef.isHermitian`, `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.ext`, `Matrix.star_eq_conjTranspose`, `Matrix.trace_mul_comm`, `Matrix.transpose_transpose`
- Mathlib.Order (2): `le_of_not_gt`, `le_trans`

The proof also uses 232 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
