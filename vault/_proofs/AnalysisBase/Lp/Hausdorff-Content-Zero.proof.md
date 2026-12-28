---
note: "Hausdorff-Content-Zero"
lean_digest: "sha256:66b9b03097da2b6e48c4f64e9324857c516a2dea2147d6ce7f837537eac8ce31"
---

<!-- generated:start -->
# Proof of Vanishing Hausdorff measure from vanishing approximating content

The record of the Lean proof of [[Hausdorff-Content-Zero]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hausdorffMeasure_eq_zero_of_content_eq_zero`, in `AnalysisBase.Lp.HausdorffBasics`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `one_pos`, `zero_add`, `zero_le`
- Mathlib.Analysis (2): `ENNReal.rpow_le_rpow`, `ENNReal.rpow_pos`
- Mathlib.Basic (2): `ENNReal.le_of_forall_pos_le_add`, `ENNReal.one_lt_top`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.not_nonempty_iff_eq_empty`
- Mathlib.MeasureTheory (1): `MeasureTheory.Measure.hausdorffMeasure_apply`
- Mathlib.Order (19): `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `iInf_le_of_le`, `iInf_lt_iff`, `iInf₂_le_of_le`, `iSup_congr_Prop`, `iSup_le`, `iSup_pos`, `le_antisymm`, `le_rfl`, `le_trans`, `lt_irrefl`, `lt_min`, `lt_of_le_of_lt`, `min_le_left`, `min_le_right`, `ne_of_lt`, `not_le`
- Mathlib.Topology (2): `ENNReal.le_tsum`, `Metric.ediam_empty`

The proof also uses 81 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
