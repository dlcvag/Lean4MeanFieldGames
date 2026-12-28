---
note: "Weakly-Bounded-Set-Is-Bounded"
lean_digest: "sha256:60710723befe4da7b1c7899619daafdc3c74ebb321f9239ff8a92c1e476c09d8"
---

<!-- generated:start -->
# Proof of Weakly and Weak-* Bounded Sets Are Norm-Bounded

The record of the Lean proof of [[Weakly-Bounded-Set-Is-Bounded]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.isBounded_iff_forall_isBounded_image_and_dual`, in `AnalysisBase.FunctionalAnalysis.OpenMappingCorollaries`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (5): `Bornology.IsBounded.exists_pos_norm_le`, `ContinuousLinearMap.lipschitzWith`, `LinearIsometry.norm_map`, `banach_steinhaus`, `dist_zero_right`
- Mathlib.Topology (3): `LipschitzWith.isBounded_image`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`

The proof also uses 99 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
