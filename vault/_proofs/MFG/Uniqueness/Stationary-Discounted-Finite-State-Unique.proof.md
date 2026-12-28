---
note: "Stationary-Discounted-Finite-State-Unique"
lean_digest: "sha256:567992359c093ae4931f8703771c02c672f1f544dcc474875b174b90953d3f79"
---

<!-- generated:start -->
# Proof of Lasry–Lions uniqueness for stationary discounted finite-state MFGs

The record of the Lean proof of [[Stationary-Discounted-Finite-State-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.stationary_discounted_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Difference-Vector]]
- [[Finite-State-Probability-Simplex]]
- [[Finite-State-Strictly-Lasry-Lions-Monotone-On]]
- [[Markov-Transition-Rate-Matrix]]
- [[Stationary-Discounted-Finite-State-MFG-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_nonpos`, `Finset.sum_sub_distrib`, `mul_add`, `mul_assoc`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_sub`, `neg_eq_zero`, `nonpos_of_mul_nonpos_right`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`
- Mathlib.Basic (1): `not_nonempty_iff`
- Mathlib.Data (5): `Finset.exists_max_image`, `Finset.mem_univ`, `Finset.univ_eq_empty`, `Finset.univ_nonempty`, `Nat.cast_zero`
- Mathlib.Order (2): `le_antisymm`, `le_of_not_gt`

The proof also uses 147 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
