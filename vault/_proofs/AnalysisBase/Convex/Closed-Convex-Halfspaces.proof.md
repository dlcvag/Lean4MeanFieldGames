---
note: "Closed-Convex-Halfspaces"
lean_digest: "sha256:6897f7435386ff1dddeba96686a40d33bac2a1bad30190889b426c6e239f8354"
---

<!-- generated:start -->
# Proof of Closed convex sets are intersections of half-spaces

The record of the Lean proof of [[Closed-Convex-Halfspaces]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.closed_convex_eq_support_halfspaces`, in `AnalysisBase.Convex.Interfaces`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `geometric_hahn_banach_closed_point`
- Mathlib.Data (2): `EReal.coe_le_coe_iff`, `Set.ext`
- Mathlib.Order (7): `LE.le.trans`, `LT.lt.le`, `Set.mem_iInter`, `iSup_le`, `le_iSup_of_le`, `le_rfl`, `not_le_of_gt`

The proof also uses 38 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
