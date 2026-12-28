---
note: "Matrix-Variance-Positive-Semidefinite"
lean_digest: "sha256:d4083042ca319f6e327da7f5a259ad44713f3e82f9e738805938f453d4155b9d"
---

<!-- generated:start -->
# Proof of Matrix variance of a symmetric-matrix-valued function is positive semidefinite

The record of the Lean proof of [[Matrix-Variance-Positive-Semidefinite]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.posSemidef_integral_sq_sub_sq`, in `AnalysisBase.Convex.TraceSquareInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_sub_distrib`, `mul_nonneg`, `mul_one`
- Mathlib.Data (4): `Matrix.mul_apply`, `Matrix.transpose_mul`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (8): `Matrix.IsSymm.apply`, `Matrix.IsSymm.eq`, `Matrix.IsSymm.sub`, `Matrix.PosSemidef.dotProduct_mulVec_nonneg`, `Matrix.conjTranspose_eq_transpose_of_trivial`, `Matrix.ext`, `Matrix.posSemidef_conjTranspose_mul_self`, `Matrix.posSemidef_iff_dotProduct_mulVec`
- Mathlib.MeasureTheory (13): `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.sub`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_undef`
- Mathlib.Order (1): `Filter.Eventually.of_forall`

The proof also uses 179 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
