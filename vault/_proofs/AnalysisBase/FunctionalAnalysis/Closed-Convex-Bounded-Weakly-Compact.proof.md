---
note: "Closed-Convex-Bounded-Weakly-Compact"
lean_digest: "sha256:ef3479d4f4ae944388f4389bf91fe616ae332eb059874fee74374d513787a487"
---

<!-- generated:start -->
# Proof of Weak Compactness of Bounded Closed Convex Sets in Reflexive Spaces

The record of the Lean proof of [[Closed-Convex-Bounded-Weakly-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.closed_convex_bounded_weakly_compact`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `LinearEquiv.apply_symm_apply`, `LinearEquiv.injective`
- Mathlib.Analysis (2): `Convex.toWeakSpace_closure`, `NormedSpace.isCompact_closure_of_isBounded`
- Mathlib.Data (3): `Function.Surjective.range_eq`, `Set.preimage_image_eq`, `Set.subset_univ`
- Mathlib.Topology (1): `IsClosed.closure_eq`

The proof also uses 72 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
