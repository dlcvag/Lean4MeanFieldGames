---
note: "Conjugate-Norm-Rpow"
lean_digest: "sha256:f35d516f008f6d4b2790c944160536d7ac07bb97978a21001ee84dc5679eab2f"
---

<!-- generated:start -->
# Proof of Conjugate of a normalized norm power

The record of the Lean proof of [[Conjugate-Norm-Rpow]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_norm_rpow`, in `AnalysisBase.Convex.PowerConjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `abs_le`, `abs_of_nonneg`, `add_nonneg`, `div_mul_cancel₀`, `le_abs_self`, `map_neg`, `map_zero`, `mul_one`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (12): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_of_unit_norm`, `Real.norm_eq_abs`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.young_inequality_eq_iff_of_nonneg`, `Real.young_inequality_of_nonneg`, `Real.zero_rpow`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_zero`
- Mathlib.Basic (1): `Real.holderConjugate_iff_eq_conjExponent`
- Mathlib.Data (7): `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.toReal_nonneg`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (9): `LE.le.trans`, `LT.lt.ne'`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `lt_trans`, `ne_bot_of_le_ne_bot`, `ne_top_of_le_ne_top`

The proof also uses 217 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
