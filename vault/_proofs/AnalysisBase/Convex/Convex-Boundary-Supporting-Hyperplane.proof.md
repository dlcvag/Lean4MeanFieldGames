---
note: "Convex-Boundary-Supporting-Hyperplane"
lean_digest: "sha256:adbb0df8e842c1e6aef6b2e2e645e0c8a4a9ffdaa65223e28be29b4481a2b7cf"
---

<!-- generated:start -->
# Proof of Supporting hyperplane at a boundary point of a convex set

The record of the Lean proof of [[Convex-Boundary-Supporting-Hyperplane]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.exists_supporting_hyperplane_of_mem_frontier`, in `AnalysisBase.Convex.EkelandTemamComplements`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (1): `geometric_hahn_banach_of_nonempty_interior_point`
- Mathlib.Data (2): `Set.Nonempty.image`, `Set.Nonempty.mono`
- Mathlib.Order (3): `csSup_le`, `le_antisymm`, `le_csSup`
- Mathlib.Topology (4): `closure_minimal`, `image_closure_subset_closure_image`, `interior_subset`, `isClosed_Iic`

The proof also uses 42 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
