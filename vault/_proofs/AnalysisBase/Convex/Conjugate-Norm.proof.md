---
note: "Conjugate-Norm"
lean_digest: "sha256:fbc5b25d9726cbd6c37feacca152575051668e61617c22686167cc075a1c7feb"
---

<!-- generated:start -->
# Proof of The conjugate of the norm

The record of the Lean proof of [[Conjugate-Norm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_norm`, in `AnalysisBase.Convex.Calculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `add_pos'`, `div_lt_iff₀`, `div_pos`, `le_abs_self`, `lt_add_one`, `map_neg`, `map_zero`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `smul_eq_mul`, `sub_zero`
- Mathlib.Analysis (7): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Real.norm_eq_abs`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Data (5): `EReal.coe_le_coe_iff`, `EReal.coe_sub`, `EReal.coe_zero`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (14): `LE.le.trans`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_bot_of_le_ne_bot`, `not_le`

The proof also uses 236 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
