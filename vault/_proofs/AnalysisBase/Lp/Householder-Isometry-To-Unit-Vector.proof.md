---
note: "Householder-Isometry-To-Unit-Vector"
lean_digest: "sha256:8d16eaa1ef11dd30e7f3813cc9aa5e2857240a7a52c60673aa7cd3eff27abc95"
---

<!-- generated:start -->
# Proof of A linear isometry of R^d maps the first basis vector to any unit vector

The record of the Lean proof of [[Householder-Isometry-To-Unit-Vector]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_linearIsometryEquiv_map_single`, in `AnalysisBase.Lp.HyperplaneSplitting`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `Real.ringHom_apply`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (5): `EuclideanSpace.inner_single_left`, `PiLp.single_eq_same`, `Submodule.reflection_sub`, `norm_nonneg`, `real_inner_self_eq_norm_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `le_of_lt`

The proof also uses 195 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
