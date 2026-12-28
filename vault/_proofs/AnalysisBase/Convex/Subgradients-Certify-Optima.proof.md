---
note: "Subgradients-Certify-Optima"
lean_digest: "sha256:47c8a038f69a98c34756bde81c7b4f7186de20084463a6f53ad79cb84e0ab35f"
---

<!-- generated:start -->
# Proof of Subgradient conditions certify optimality

The record of the Lean proof of [[Subgradients-Certify-Optima]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.subgradients_certify_optima`, in `AnalysisBase.Convex.Optimality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]
- [[Fenchel-Young]]
- [[Fenchel-Equality]]
- [[Zero-Gap-Subgradients]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `neg_apply`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Data (12): `EReal.add_ne_top_iff_ne_top₂`, `EReal.add_top_of_ne_bot`, `EReal.bot_sub`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.sub_top`, `EReal.top_add_of_ne_bot`, `Nat.cast_zero`
- Mathlib.Order (9): `LE.le.trans_eq`, `iInf_le`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_iSup`, `le_of_not_gt`, `lt_top_iff_ne_top`, `ne_of_lt`

The proof also uses 126 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
