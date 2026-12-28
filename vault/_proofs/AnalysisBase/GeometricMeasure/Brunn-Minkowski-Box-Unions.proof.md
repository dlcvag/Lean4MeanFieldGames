---
note: "Brunn-Minkowski-Box-Unions"
lean_digest: "sha256:aa326fa9ae31d5f9d84ec3121f89485151d85637b85a2a34b03704c826bd3312"
---

<!-- generated:start -->
# Proof of Brunn-Minkowski inequality for finite unions of boxes

The record of the Lean proof of [[Brunn-Minkowski-Box-Unions]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.brunn_minkowski_boxUnion`, in `AnalysisBase.GeometricMeasure.BrunnMinkowski`

## Prerequisites

### Used in the statement

- [[Coordinate-Box]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Finset.mul_prod_erase`, `Finset.prod_congr`, `Finset.prod_div_distrib`, `Finset.prod_eq_zero`, `Finset.prod_nonneg`, `Finset.prod_pos`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const`, `List.sum_eq_zero`, `List.sum_nonneg`, `NeZero.pos`, `Set.add_subset_add`, `add_comm`, `add_div`, `add_le_add`, `add_lt_add`, `add_mul`, `add_nonneg`, `add_pos`, `add_zero`, `div_le_one`, `div_lt_one`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `mul_add`, `mul_inv_cancel₀`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `nsmul_eq_mul`, `one_div`, `one_div_mul_cancel`, `one_mul`, `one_ne_zero`, `pow_le_pow_left₀`, `pow_nonneg`, `sub_eq_zero_of_eq`, `sub_pos`, `zero_add`
- Mathlib.Analysis (9): `Real.div_rpow`, `Real.finsetProd_rpow`, `Real.geom_mean_le_arith_mean_weighted`, `Real.mul_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`
- Mathlib.Basic (3): `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_prod_of_nonneg`
- Mathlib.Data (18): `Finset.mem_univ`, `Finset.ne_of_mem_erase`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_zero`, `Set.disjoint_left`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_iUnion_eq_left`, `Set.iUnion_iUnion_eq_or_left`, `Set.iUnion_of_empty`, `Set.inter_subset_left`, `Set.mem_iUnion₂`, `Set.mem_univ`, `Set.mem_univ_pi`, `Set.union_subset`
- Mathlib.Logic (2): `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (6): `IsCompact.measurableSet`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_add_inter`, `MeasureTheory.volume_pi_pi`, `Real.volume_Icc`
- Mathlib.Order (24): `Disjoint.mono`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.mem_Icc`, `Set.mem_Ioo`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_lt`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (13): `Continuous.add`, `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.fun_sub`, `Continuous.inf`, `Continuous.sup`, `IsCompact.add`, `IsCompact.union`, `continuous_const`, `continuous_id'`, `continuous_mul_const`, `intermediate_value_Icc`, `isCompact_univ_pi`

The proof also uses 478 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
