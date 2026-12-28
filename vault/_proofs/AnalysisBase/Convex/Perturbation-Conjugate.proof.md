---
note: "Perturbation-Conjugate"
lean_digest: "sha256:638f721a93bfc483405d08a941646954f3b59f2d8468fbd93b1aa9900803f12e"
---

<!-- generated:start -->
# Proof of The conjugate of the perturbation function

The record of the Lean proof of [[Perturbation-Conjugate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.perturbation_conjugate`, in `AnalysisBase.Convex.FenchelRockafellar`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_le_add`, `map_add`, `neg_apply`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (13): `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.coe_add`, `EReal.coe_add_top`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_sub`, `EReal.sub_le_sub`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `Nat.cast_zero`
- Mathlib.Order (18): `Equiv.iSup_comp`, `LT.lt.not_ge`, `bot_le`, `iInf_le`, `iSup_bot`, `iSup_comm`, `iSup_le`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iSup`, `le_iSup_of_le`, `le_of_not_gt`, `le_rfl`, `le_top`, `ne_top_of_lt`, `not_le_of_gt`, `top_ne_bot`

The proof also uses 139 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
