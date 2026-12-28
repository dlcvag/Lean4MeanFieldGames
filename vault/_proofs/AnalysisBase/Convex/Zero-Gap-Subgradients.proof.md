---
note: "Zero-Gap-Subgradients"
lean_digest: "sha256:176987f6b0bd17e184d41ce4202ecfead470dcbb85c438e4066f45e4ebea3999"
---

<!-- generated:start -->
# Proof of Zero duality gap and subgradients

The record of the Lean proof of [[Zero-Gap-Subgradients]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.zero_gap_iff_subgradients`, in `AnalysisBase.Convex.Optimality`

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

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `neg_apply`, `sub_eq_zero_of_eq`
- Mathlib.Data (3): `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `Nat.cast_zero`
- Mathlib.Order (1): `ne_of_lt`

The proof also uses 113 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
