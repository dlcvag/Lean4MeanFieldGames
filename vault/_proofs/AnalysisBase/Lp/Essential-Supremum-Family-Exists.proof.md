---
note: "Essential-Supremum-Family-Exists"
lean_digest: "sha256:1b5663d6fb9b4f30df18e81220e206cf64ff1ca1fabd1217a364beda07acef95"
---

<!-- generated:start -->
# Proof of Existence of the Essential Supremum of a Family of Measurable Functions

The record of the Lean proof of [[Essential-Supremum-Family-Exists]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_essential_supremum_ereal`, in `AnalysisBase.Lp.EssentialEnvelope`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `exists_rat_btwn`, `exists_rat_gt`, `exists_rat_lt`
- Mathlib.Data (8): `EReal.bot_lt_coe`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `Set.Countable.to_subtype`, `Set.countable_iUnion`, `Set.countable_range`, `Set.mem_iUnion₂`, `Set.mem_range_self`
- Mathlib.MeasureTheory (5): `Measurable.biSup`, `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_ball_iff`, `measurableSet_Ioi`
- Mathlib.Order (11): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.trans`, `Set.mem_iUnion`, `Set.mem_sUnion`, `iSup₂_le`, `le_biSup`, `lt_irrefl`, `not_lt_bot`, `not_lt_of_ge`, `not_top_lt`

The proof also uses 65 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
