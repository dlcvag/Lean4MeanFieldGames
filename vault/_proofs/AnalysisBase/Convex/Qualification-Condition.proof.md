---
note: "Qualification-Condition"
lean_digest: "sha256:4ea25d9b5841c1a60b3cd5a51d09d53d8f2ce6da1acf34098f7e13598eeed645"
---

<!-- generated:start -->
# Proof of The qualification condition

The record of the Lean proof of [[Qualification-Condition]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.continuity_qualification_iff`, in `AnalysisBase.Convex.FenchelRockafellar`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (1): `Nat.le_ceil`
- Mathlib.Analysis (3): `Convex.interior`, `ConvexOn.continuousOn_tfae`, `ConvexOn.subset`
- Mathlib.Data (9): `EReal.coe_le_coe_iff`, `EReal.coe_toReal`, `List.TFAE.out`, `Set.Nonempty.ne_empty`, `Set.Nonempty.to_subtype`, `Set.ext`, `Set.mem_univ`, `Set.nonempty_iff_ne_empty`, `Set.univ_nonempty`
- Mathlib.Order (7): `Filter.Tendsto.eventually`, `Filter.eventually_map`, `Filter.mem_comap`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `Set.mem_iUnion`
- Mathlib.Topology (20): `Continuous.continuousAt`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousOn.continuousAt`, `EReal.continuous_coe_iff`, `IsClosed.closure_eq`, `IsNowhereDense.eq_1`, `IsOpen.baireSpace`, `IsOpen.mem_nhds`, `LowerSemicontinuous.comp`, `LowerSemicontinuous.isClosed_preimage`, `continuous_id`, `continuous_subtype_val`, `eventually_lt_nhds`, `interior_iUnion_of_isClosed`, `interior_subset`, `interior_univ`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `nhds_subtype_eq_comap`

The proof also uses 124 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
