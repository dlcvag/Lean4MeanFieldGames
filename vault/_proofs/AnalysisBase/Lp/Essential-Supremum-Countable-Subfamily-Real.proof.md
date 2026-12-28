---
note: "Essential-Supremum-Countable-Subfamily-Real"
lean_digest: "sha256:34b63376f007ede6b6febedf0e65493d50449ac6e1443322cf7932668f3435e0"
---

<!-- generated:start -->
# Proof of Finite-Valued Essential Supremum Under an Upper Bound

The record of the Lean proof of [[Essential-Supremum-Countable-Subfamily-Real]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_countable_subfamily_essential_supremum_real`, in `AnalysisBase.Lp.EssentialEnvelope`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Essential-Supremum-Countable-Subfamily]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Data (10): `EReal.bot_lt_coe`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `Finset.exists_mem_eq_sup'`, `Finset.le_sup'`, `Finset.mem_range`, `Finset.nonempty_range_add_one`
- Mathlib.MeasureTheory (3): `Measurable.coe_real_ereal`, `Measurable.ereal_toReal`, `MeasureTheory.ae_all_iff`
- Mathlib.Order (15): `Eq.trans_le`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.trans_le`, `iSup_le`, `iSup₂_le`, `le_antisymm`, `le_iSup`, `le_iSup₂_of_le`, `le_rfl`, `ne_of_gt`, `ne_of_lt`
- Mathlib.Topology (1): `EReal.tendsto_toReal`

The proof also uses 44 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
