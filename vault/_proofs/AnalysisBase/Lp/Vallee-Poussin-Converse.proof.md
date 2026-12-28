---
note: "Vallee-Poussin-Converse"
lean_digest: "sha256:4197c9a12adad2a1d6780142098e59b0a8af2c83c73be86958b10d3a0bb98d93"
---

<!-- generated:start -->
# Proof of The converse of the de la Vallée-Poussin criterion

The record of the Lean proof of [[Vallee-Poussin-Converse]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_superlinear_of_uniformIntegrable`, in `AnalysisBase.Lp.ValleePoussin`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Unif-Integrable]]
- [[Mathlib-Uniform-Integrable]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (27): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_sub_distrib`, `Nat.le_ceil`, `Set.indicator_of_mem`, `abs_nonneg`, `add_add_add_comm`, `add_le_add`, `add_lt_add_of_lt_of_le`, `add_mul`, `add_nonneg`, `inv_pos_of_pos`, `le_div_iff₀`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `pow_pos`, `sub_le_sub_right`, `zero_le`, `zero_lt_one`
- Mathlib.Analysis (4): `Real.enorm_eq_ofReal_abs`, `convex_Ici`, `summable_geometric_of_lt_one`, `tsum_geometric_inv_two`
- Mathlib.Basic (8): `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (6): `Finset.card_range`, `Finset.mem_range`, `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_ofPred_eq`
- Mathlib.MeasureTheory (15): `ENNReal.measurable_ofReal`, `Measurable.abs`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.ennreal_ofReal`, `Measurable.sub_const`, `Measurable.sup_const`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.UniformIntegrable.spec`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_enorm_le_eLpNorm_one`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_tsum`, `measurable_abs`, `measurable_id'`
- Mathlib.Order (15): `Filter.tendsto_atTop_atTop`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_le_max`, `not_lt`
- Mathlib.Topology (6): `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.tsum_le_tsum`, `Summable.sum_le_tsum`, `summable_of_ne_finset_zero`, `tsum_eq_sum`, `tsum_nonneg`

The proof also uses 260 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
