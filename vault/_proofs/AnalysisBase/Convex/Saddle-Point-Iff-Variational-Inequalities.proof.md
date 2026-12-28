---
note: "Saddle-Point-Iff-Variational-Inequalities"
lean_digest: "sha256:5c9d18c7a5765aea2cd5e0fae7b4a51f90a6011bce9a3869a400711f253adb4d"
---

<!-- generated:start -->
# Proof of Variational Inequality Characterization of Saddle Points

The record of the Lean proof of [[Saddle-Point-Iff-Variational-Inequalities]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.isSaddlePointOn_iff_variational_inequalities`, in `AnalysisBase.Convex.SaddlePoints`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `add_zero`, `inv_mul_le_iff₀`, `le_inv_mul_iff₀`, `mul_one`, `neg_apply`, `neg_le_neg`, `neg_le_neg_iff`, `neg_nonneg`, `one_pos`, `sub_nonneg`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (3): `ConcaveOn.neg`, `HasDerivAt.neg`, `HasDerivAt.tendsto_slope_zero_right`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (5): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `le_of_not_gt`
- Mathlib.Topology (3): `Ioo_mem_nhdsGT`, `ge_of_tendsto`, `le_of_tendsto`

The proof also uses 220 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
