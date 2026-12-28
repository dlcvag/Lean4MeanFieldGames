---
note: "Potential-Simplex-VI-Iff-KKT-On-Support"
lean_digest: "sha256:dd0344c7fde2c242a118fdde7944cb080d0324c4bd55a860174546407e2d07c3"
---

<!-- generated:start -->
# Proof of Equivalence of simplex variational inequality and KKT support conditions

The record of the Lean proof of [[Potential-Simplex-VI-Iff-KKT-On-Support]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Potential.potential_vi_iff_kkt_on_support`, in `MFG.Potential.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Probability-Simplex]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.sum_congr`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_pi_single'`, `Finset.sum_sub_distrib`, `Pi.single_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `ite_mul`, `mul_comm`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_sub`, `one_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`
- Mathlib.Data (2): `Finset.mem_univ`, `Nat.cast_zero`
- Mathlib.Order (4): `Eq.le`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_of_not_gt`

The proof also uses 130 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
