---
note: "Interior-Lipschitz"
lean_digest: "sha256:22ee24c805f3d7ca7327be96c8d68d990d2f13e17c8aafc4b6c65c058bf15528"
---

<!-- generated:start -->
# Proof of Lipschitz continuity in the interior of the domain

The record of the Lean proof of [[Interior-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.interior_locally_lipschitz`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `exists_nat_ge`
- Mathlib.Analysis (3): `Convex.interior`, `ConvexOn.continuousOn_tfae`, `ConvexOn.subset`
- Mathlib.Data (8): `EReal.coe_le_coe`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.toReal_coe`, `EReal.toReal_le_toReal`, `List.TFAE.out`, `Set.eq_univ_of_forall`, `Set.mem_image_of_mem`
- Mathlib.Order (5): `Filter.inter_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `Set.mem_iUnion`
- Mathlib.Topology (12): `IsOpen.baireSpace`, `IsOpen.isOpenMap_subtype_val`, `IsOpen.mem_nhds`, `IsOpen.nhdsWithin_eq`, `LipschitzOnWith.mono`, `LowerSemicontinuous.comp`, `LowerSemicontinuous.isClosed_preimage`, `Metric.mem_nhds_iff`, `continuous_subtype_val`, `interior_subset`, `isOpen_interior`, `nonempty_interior_of_iUnion_of_closed`

The proof also uses 98 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
