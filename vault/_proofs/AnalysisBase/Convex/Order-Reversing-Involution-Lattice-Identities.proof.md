---
note: "Order-Reversing-Involution-Lattice-Identities"
lean_digest: "sha256:c31863e1e0b212c52fad6219d75926052e47b0bfd6686308dcf09ca085dec867"
---

<!-- generated:start -->
# Proof of An order-reversing involution exchanges suprema and envelopes of infima

The record of the Lean proof of [[Order-Reversing-Involution-Lattice-Identities]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.orderReversingInvolution_convexEnvelopeInf`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`
- `AnalysisBase.Convex.orderReversingInvolution_iSup`, in `AnalysisBase.Convex.LegendreCharacterizationLemmas.Basic`

## Prerequisites

### Used in the statement

- [[Extended-Real-Convex-Function]]
- [[Legendre-Characterization-Class]]
- [[Convex-Envelope-Of-Infimum]]
- [[Order-Reversing-Involution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `add_le_add`, `add_zero`, `div_one`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`
- Mathlib.Analysis (1): `convex_iInter`
- Mathlib.Data (15): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.bot_lt_coe`, `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_mul`, `EReal.coe_mul_bot_of_pos`, `EReal.coe_mul_top_of_pos`, `EReal.coe_ne_bot`, `EReal.top_add_of_ne_bot`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Order (19): `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `bot_le`, `eq_or_lt_of_le`, `iSup_eq_bot`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `ne_bot_of_le_ne_bot`, `ne_of_gt`, `not_le`, `top_ne_bot`, `top_unique`
- Mathlib.Topology (1): `lowerSemicontinuous_iSup`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
