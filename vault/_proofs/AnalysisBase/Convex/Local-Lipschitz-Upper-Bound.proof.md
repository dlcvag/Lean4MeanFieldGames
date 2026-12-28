---
note: "Local-Lipschitz-Upper-Bound"
lean_digest: "sha256:c6d161ced39a097bdaf0b80f3e21adc6a1234b743cafb008c395253d3715840f"
---

<!-- generated:start -->
# Proof of Local Lipschitz bound from an upper bound

The record of the Lean proof of [[Local-Lipschitz-Upper-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.local_lipschitz_of_upper_bound`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `abs_le`, `abs_nonneg`, `add_zero`, `le_abs_self`, `mul_one`, `neg_abs_le`, `neg_zero`, `smul_eq_mul`, `sub_zero`, `two_smul`, `zero_add`
- Mathlib.Analysis (7): `ConvexOn.exists_lipschitzOnWith_of_isBounded`, `ConvexOn.subset`, `Real.norm_eq_abs`, `convex_ball`, `dist_eq_norm`, `isBounded_iff_forall_norm_le`, `norm_sub_rev`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `Int.cast_neg`, `Int.cast_ofNat`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (4): `le_of_not_gt`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `ne_top_of_le_ne_top`

The proof also uses 250 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
