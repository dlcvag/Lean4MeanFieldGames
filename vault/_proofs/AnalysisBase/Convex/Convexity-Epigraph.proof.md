---
note: "Convexity-Epigraph"
lean_digest: "sha256:ced6f7c04b5d8c38097b3047898184f07e61548e9b20665328d47a696778adc1"
---

<!-- generated:start -->
# Proof of Convexity through the epigraph

The record of the Lean proof of [[Convexity-Epigraph]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_iff_convex_real_epigraph`, in `AnalysisBase.Convex.Interfaces`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `convexOn_iff_convex_epigraph`
- Mathlib.Data (6): `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.toReal_le_toReal`, `Set.ext`
- Mathlib.Order (2): `LE.le.trans_lt`, `LT.lt.ne`

The proof also uses 48 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
