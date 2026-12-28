---
note: "Nonnegative-Function-Indicator-Series"
lean_digest: "sha256:2eac1867c805cfcedfcb8dc398e1938592eb5de1e4f344708c18f6223e47d09f"
---

<!-- generated:start -->
# Proof of Harmonic indicator-series representation of nonnegative measurable functions

The record of the Lean proof of [[Nonnegative-Function-Indicator-Series]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_measurableSet_eq_tsum_indicator`, in `AnalysisBase.Lp.DecompositionNonnegative`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Finset.sum_congr`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_range_succ`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_apply`, `add_comm`, `add_le_add`, `add_zero`, `div_pos`, `one_div`, `sub_nonneg`, `sub_self`, `tsub_add_cancel_of_le`, `tsub_pos_of_lt`
- Mathlib.Analysis (1): `Real.tendsto_sum_range_one_div_nat_succ_atTop`
- Mathlib.Basic (6): `ENNReal.ofReal_add`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_one`, `ENNReal.ofReal_zero`
- Mathlib.Data (6): `Finset.range_mono`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.le_induction`
- Mathlib.MeasureTheory (4): `Measurable.add`, `Measurable.ite`, `measurableSet_le`, `measurable_const`
- Mathlib.Order (17): `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_gt_atTop`, `Filter.eventually_atTop`, `Filter.eventually_ge_atTop`, `Filter.tendsto_add_atTop_nat`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne_top`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_lt`, `not_le`
- Mathlib.Topology (3): `ENNReal.tendsto_inv_nat_nhds_zero`, `ENNReal.tsum_eq_iSup_nat`, `ge_mem_nhds`

The proof also uses 204 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
