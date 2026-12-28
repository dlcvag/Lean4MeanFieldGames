---
note: "Discrete-Time-Finite-State-MFG-Unique"
lean_digest: "sha256:34d614f3ce6f18caff985f6d387e2b172d8f6b79f84fce1f3d59ecd88fd7d001"
---

<!-- generated:start -->
# Proof of Lasry–Lions uniqueness for discrete-time finite-state MFGs with separated own-row costs

The record of the Lean proof of [[Discrete-Time-Finite-State-MFG-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Uniqueness.discrete_time_mfg_unique_of_lasryLions`, in `MFG.Uniqueness.FiniteState`

## Prerequisites

### Used in the statement

- [[Finite-State-Probability-Simplex]]
- [[Discrete-Time-Markov-Kernel]]
- [[Discrete-Time-Finite-State-MFG-Solution]]
- [[Finite-State-Lasry-Lions-Monotone-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Markov-Kernel-Pushforward-Mem-ProbSimplex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero_iff_of_nonneg`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Finset.sum_range_succ`, `Finset.sum_sub_distrib`, `add_nonneg`, `mul_comm`, `mul_eq_zero`, `mul_nonneg`, `mul_sub`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `tsub_zero`
- Mathlib.Data (3): `Finset.mem_range`, `Finset.mem_univ`, `Nat.cast_zero`
- Mathlib.Order (6): `LT.lt.le`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`

The proof also uses 207 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
