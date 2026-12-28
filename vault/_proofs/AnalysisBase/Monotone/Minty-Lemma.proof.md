---
note: "Minty-Lemma"
lean_digest: "sha256:1205a9e46fc503c1d6f9db0fd8a54e7b222e368fa736553bf058c8524446c16a"
---

<!-- generated:start -->
# Proof of Minty's lemma

The record of the Lean proof of [[Minty-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.strong_vi_of_weak_vi`, in `AnalysisBase.Monotone.VariationalInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Hemicontinuous-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `add_zero`, `map_sub`, `mul_nonneg_iff_of_pos_left`, `mul_one`, `one_smul`, `smul_eq_mul`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (1): `Convex.add_smul_sub_mem`
- Mathlib.Data (5): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (4): `Filter.eventually_of_mem`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `le_rfl`
- Mathlib.Topology (5): `ContinuousLinearMap.map_smul`, `ContinuousWithinAt.mono`, `ge_of_tendsto`, `left_nhdsWithin_Ioc_neBot`, `self_mem_nhdsWithin`

The proof also uses 161 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
