---
note: "Lagrangian-Convex-First"
lean_digest: "sha256:05c20f5465dad57174384bb66ae34b027098d6f6fa176e7f7218914c0559697a"
---

<!-- generated:start -->
# Proof of Convexity of the Lagrangian in the primal variable

The record of the Lean proof of [[Lagrangian-Convex-First]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangian_convex_fst`, in `AnalysisBase.Convex.Lagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Of-Perturbed-Problem]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_zero`, `map_add`, `neg_neg`, `one_mul`, `one_smul`, `zero_add`, `zero_lt_one`, `zero_smul`
- Mathlib.Data (15): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.neg_le_neg_iff`, `EReal.top_add_of_ne_bot`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (15): `LE.le.trans`, `LT.lt.le`, `bot_le`, `eq_or_lt_of_le`, `iInf_le`, `iInf_lt_iff`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_iSup`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `not_le_of_gt`, `not_lt_bot`

The proof also uses 194 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
