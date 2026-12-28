---
note: "Inverse-Subgradient"
lean_digest: "sha256:d3020429dfc3f48e37477fb5b479242ded4da8e8d9c1bd053e72a869f9b32cdb"
---

<!-- generated:start -->
# Proof of Inverse subgradient relation

The record of the Lean proof of [[Inverse-Subgradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.inverse_subgradient`, in `AnalysisBase.Convex.Biconjugation`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]
- [[Biconjugate]]
- [[Conjugate-Proper]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_comm`, `map_sub`, `sub_eq_zero_of_eq`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (9): `EReal.add_top_of_ne_bot`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_ne_top`, `EReal.coe_sub`, `EReal.sub_top`, `EReal.top_add_of_ne_bot`, `Nat.cast_zero`
- Mathlib.Order (6): `bot_le`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_top`

The proof also uses 151 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
