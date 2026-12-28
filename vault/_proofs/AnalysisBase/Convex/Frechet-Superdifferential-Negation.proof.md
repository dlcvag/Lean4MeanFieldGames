---
note: "Frechet-Superdifferential-Negation"
lean_digest: "sha256:42befa07bdd9deb83f2ec3350117fa6b1bcccaaa7bcdcc5c71c50298c5cee208"
---

<!-- generated:start -->
# Proof of Superdifferential of a function as the negative of the subdifferential of its negative

The record of the Lean proof of [[Frechet-Superdifferential-Negation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.frechetSuperdiff_eq_neg_frechetSubdiff_neg`, in `AnalysisBase.Convex.FrechetDifferentials`

## Prerequisites

### Used in the statement

- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Set.mem_neg`
- Mathlib.Analysis (1): `inner_neg_left`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.ext`
- Mathlib.Order (3): `Filter.mp_mem`, `Filter.univ_mem'`, `le_of_not_gt`

The proof also uses 103 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
