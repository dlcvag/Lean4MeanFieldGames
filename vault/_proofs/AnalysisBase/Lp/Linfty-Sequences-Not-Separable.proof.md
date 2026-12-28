---
note: "Linfty-Sequences-Not-Separable"
lean_digest: "sha256:00f1b4f418a33bfb99b3d60245561a369035f46880f5bc52640c715d9435268c"
---

<!-- generated:start -->
# Proof of Non-Separability of $\ell^\infty$

The record of the Lean proof of [[Linfty-Sequences-Not-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.not_separableSpace_lp_infty`, in `AnalysisBase.Lp.SequenceSpaces`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `abs_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_one`, `neg_neg_of_pos`, `one_pos`
- Mathlib.Analysis (3): `dist_eq_norm`, `lp.norm_apply_le_norm`, `memℓp_infty`
- Mathlib.Basic (1): `ENNReal.top_ne_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (2): `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (2): `Metric.mem_closure_range_iff`, `TopologicalSpace.exists_dense_seq`

The proof also uses 134 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
