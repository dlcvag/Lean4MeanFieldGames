---
note: "Sion-Minimax"
lean_digest: "sha256:b4c76f251ddd97d40f22f776fee3cc65cd24ec6823eedb1dd2ad6e3008b7542a"
---

<!-- generated:start -->
# Proof of Sion's minimax theorem

The record of the Lean proof of [[Sion-Minimax]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.sion_minimax`, in `AnalysisBase.Convex.Minimax`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `QuasiconcaveOn.monotone_comp`, `QuasiconvexOn.monotone_comp`
- Mathlib.Order (1): `OrderEmbedding.monotone`
- Mathlib.Topology (4): `Continuous.comp_lowerSemicontinuousOn`, `Continuous.comp_upperSemicontinuousOn`, `Sion.minimax'`, `continuous_coe_real_ereal`

The proof also uses 46 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
