---
note: "Non-Lebesgue-Measurable-Set"
lean_digest: "sha256:0bbe25a2c865098ba800ecedf61f1b43fcb47380b49121efb02838eebdf3ecdf"
---

<!-- generated:start -->
# Proof of A set of reals that is not Lebesgue measurable

The record of the Lean proof of [[Non-Lebesgue-Measurable-Set]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_not_nullMeasurableSet_real`, in `AnalysisBase.Lp.VitaliSet`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Int.floor_le`, `Int.lt_floor_add_one`, `Right.add_pos_of_nonneg_of_pos`, `add_neg_cancel_right`, `div_eq_div_iff`, `div_le_div_iff₀`, `div_pos`, `neg_add_cancel_right`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `two_pos`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (19): `Function.onFun.eq_1`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Rat.cast_add`, `Rat.cast_div`, `Rat.cast_intCast`, `Rat.cast_natCast`, `Rat.cast_neg`, `Rat.cast_ofNat`, `Rat.cast_one`, `Rat.cast_sub`, `Rat.cast_zero`, `Set.disjoint_left`, `Set.eq_univ_of_forall`, `Set.ext`, `Set.iUnion_subset`, `Set.mem_image`, `Set.mem_preimage`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Logic (1): `Pairwise.mono`
- Mathlib.MeasureTheory (9): `Disjoint.aedisjoint`, `MeasureTheory.NullMeasurableSet.preimage`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_iUnion₀`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_preimage_add_right`, `Real.volume_Icc`, `Real.volume_univ`
- Mathlib.Order (5): `LT.lt.ne'`, `Set.mem_iUnion`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (2): `ENNReal.tsum_const_eq_top_of_ne_zero`, `tsum_zero`

The proof also uses 276 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
