---
note: "Positive-Semidefinite-Norm-Le-Trace"
lean_digest: "sha256:68ad806f216926f74a8194c213b9d5f6c2bb8d73ef71e206be57ae44a15375a4"
---

<!-- generated:start -->
# Proof of Operator norm of a positive semidefinite map is at most its trace

The record of the Lean proof of [[Positive-Semidefinite-Norm-Le-Trace]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.opNorm_le_trace_of_isPositive`, in `AnalysisBase.Convex.HessianTraceInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Real.ringHom_apply`, `abs_of_nonneg`, `even_two_mul`, `le_of_sq_le_sq`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pow`, `one_pow`, `pow_le_pow_left₀`
- Mathlib.Analysis (12): `ContinuousLinearMap.opNorm_le_bound`, `LinearMap.IsPositive.isSymmetric`, `LinearMap.IsSymmetric.apply_eigenvectorBasis`, `LinearMap.IsSymmetric.trace_eq_sum_eigenvalues`, `OrthonormalBasis.orthonormal`, `OrthonormalBasis.sum_sq_norm_inner_right`, `RCLike.re_to_real`, `Real.norm_eq_abs`, `inner_self_eq_norm_sq_to_K`, `norm_mul`, `norm_nonneg`, `real_inner_smul_left`
- Mathlib.Data (1): `Finset.mem_univ`

The proof also uses 105 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
