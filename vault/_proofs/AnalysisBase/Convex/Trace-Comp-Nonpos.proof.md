---
note: "Trace-Comp-Nonpos"
lean_digest: "sha256:8aa879876d8e74fb9edfe4d6ccc1ee856df0c6ffbc3666802f44436c81dc3aaa"
---

<!-- generated:start -->
# Proof of Trace of a positive semidefinite map against a negative semidefinite one

The record of the Lean proof of [[Trace-Comp-Nonpos]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.trace_comp_nonpos_of_isPositive_neg`, in `AnalysisBase.Convex.HessianTraceInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Finset.sum_nonpos`, `Real.ringHom_apply`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `one_pow`
- Mathlib.Analysis (9): `LinearMap.IsPositive.isSymmetric`, `LinearMap.IsSymmetric.apply_eigenvectorBasis`, `LinearMap.trace_eq_sum_inner`, `OrthonormalBasis.orthonormal`, `RCLike.re_to_real`, `inner_neg_left`, `inner_self_eq_norm_sq_to_K`, `real_inner_comm`, `real_inner_smul_left`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 126 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
