---
note: "Essential-Supremum-Countable-Subfamily"
lean_digest: "sha256:22b96687becead01412b2438590fa833ec8fd1797b4fdfe81d602b42e9522d4c"
---

<!-- generated:start -->
# Proof of Countable-Subfamily Realization of the Essential Supremum

The record of the Lean proof of [[Essential-Supremum-Countable-Subfamily]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_ereal`, in `AnalysisBase.Lp.EssentialEnvelope`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `exists_rat_btwn`, `exists_rat_gt`, `exists_rat_lt`
- Mathlib.Data (12): `EReal.bot_lt_coe`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `Set.Countable.exists_eq_range`, `Set.Countable.insert`, `Set.Countable.to_subtype`, `Set.countable_iUnion`, `Set.countable_range`, `Set.insert_nonempty`, `Set.mem_iUnion₂`, `Set.mem_insert_of_mem`, `Set.mem_range_self`
- Mathlib.MeasureTheory (5): `Measurable.iSup`, `MeasureTheory.Measure.exists_ae_subset_biUnion_countable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_ball_iff`, `measurableSet_Ioi`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.EventuallyLE.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.trans`, `Set.mem_iUnion`, `Set.mem_sUnion`, `biSup_mono`, `iSup_le`, `iSup₂_le`, `le_antisymm`, `le_biSup`, `le_iSup`, `le_iSup_of_le`, `le_iSup₂_of_le`, `le_rfl`, `lt_irrefl`, `not_lt_bot`, `not_lt_of_ge`, `not_top_lt`
- Mathlib.Topology (1): `tendsto_atTop_iSup`

The proof also uses 75 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
