---
note: "Conjugate-Convex"
lean_digest: "sha256:9e84b550dd1d5cb800e5e006578c775c9cca4e438ddfeb7f669957b76a56eefe"
---

<!-- generated:start -->
# Proof of Convexity of the conjugate

The record of the Lean proof of [[Conjugate-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_convex`, in `AnalysisBase.Convex.Conjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `add_apply`, `mul_le_mul_of_nonneg_left`, `one_mul`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Data (8): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_top`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.sub_top`, `EReal.toReal_le_toReal`, `Nat.cast_zero`
- Mathlib.Order (5): `LE.le.trans_lt`, `iSup_le`, `le_iSup`, `le_of_not_gt`, `ne_of_lt`

The proof also uses 139 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
