---
note: "Optima-Subgradients"
lean_digest: "sha256:8e841c523d9561c5251038c1c613739eecce6ab75de9a100ebbc27cb1e71d6ae"
---

<!-- generated:start -->
# Proof of Optima satisfy the subgradient conditions

The record of the Lean proof of [[Optima-Subgradients]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.optima_satisfy_subgradients_of_strong_duality`, in `AnalysisBase.Convex.Optimality`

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
- [[Zero-Gap-Subgradients]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `neg_eq_zero`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`
- Mathlib.Basic (1): `Iff.ne`
- Mathlib.Data (4): `EReal.add_ne_bot_iff`, `EReal.coe_eq_coe_iff`, `EReal.neg_eq_bot_iff`, `Nat.cast_zero`
- Mathlib.Order (7): `iInf_le`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_iSup`, `lt_top_iff_ne_top`, `ne_of_lt`

The proof also uses 114 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
