---
note: "Schauder-Fixed-Point"
lean_digest: "sha256:c0e79137be1fb7076e15b55a04454858b84b3331ceda07727ca0442e142804d0"
---

<!-- generated:start -->
# Proof of Schauder's fixed-point theorem

The record of the Lean proof of [[Schauder-Fixed-Point]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FixedPoints.schauder_fixed_point`, in `AnalysisBase.FixedPoints.Schauder`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (40): `Equiv.swap_mul_self`, `Fin.sum_univ_succ`, `Finset.card_filter`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_insert`, `Finset.sum_lt_sum`, `Finset.sum_mul`, `Finset.sum_smul`, `Finset.sum_sub_distrib`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `abs_zero`, `add_le_add`, `add_sub_cancel_right`, `add_zero`, `div_le_one`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_left_cancel`, `mul_lt_mul_of_pos_left`, `mul_one`, `neg_eq_zero`, `one_div`, `one_mul`, `one_pos`, `one_smul`, `smul_sub`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (11): `Continuous.norm`, `Convex.sum_mem`, `Real.norm_of_nonneg`, `dist_eq_norm`, `norm_nonneg`, `norm_smul`, `norm_sub_le_norm_sub_add_norm_sub`, `norm_sub_rev`, `norm_sum_le`, `pi_norm_le_iff_of_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Data (51): `Fin.castSucc_injective`, `Fin.castSucc_ne_last`, `Fin.cons_succ`, `Fin.cons_zero`, `Fin.eq_castSucc_or_eq_last`, `Fin.eq_zero`, `Fin.find_le_of_pos`, `Fin.find_spec`, `Fin.neZero`, `Fin.snoc_castSucc`, `Fin.snoc_init_self`, `Fin.snoc_last`, `Fin.tail.eq_1`, `Finset.Nonempty.card_pos`, `Finset.card_bij`, `Finset.card_empty`, `Finset.card_erase_add_one`, `Finset.card_erase_of_mem`, `Finset.card_fin`, `Finset.card_image_le`, `Finset.card_image_of_injective`, `Finset.card_insert_of_notMem`, `Finset.card_pair`, `Finset.card_pos`, `Finset.card_singleton`, `Finset.eq_empty_or_nonempty`, `Finset.eq_of_subset_of_card_le`, `Finset.ext`, `Finset.filter_empty`, `Finset.filter_insert`, `Finset.induction`, `Finset.injOn_of_card_image_eq`, `Finset.mem_erase`, `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_insert`, `Finset.mem_of_mem_erase`, `Finset.mem_singleton`, `Finset.mem_univ`, `Fintype.sum_prod_type`, `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.strong_induction_on`, `Set.Finite.coe_toFinset`, `Set.Finite.mem_toFinset`, `Set.ext`, `Set.mem_iUnion₂`, `Set.mem_univ_pi`
- Mathlib.Logic (13): `Equiv.Perm.ext`, `Equiv.apply_symm_apply`, `Equiv.injective`, `Equiv.mk.congr_simp`, `Equiv.swap_apply_left`, `Equiv.swap_apply_of_ne_of_ne`, `Equiv.swap_apply_right`, `Equiv.symm_apply_apply`, `Equiv.symm_apply_eq`, `finRotate_apply`, `finRotate_last`, `finRotate_of_lt`, `finRotate_symm_apply`
- Mathlib.Order (22): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `StrictMono.tendsto_atTop`, `eq_or_lt_of_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `max_eq_left`, `ne_of_gt`, `not_lt`, `not_lt_of_ge`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (30): `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.div`, `Continuous.max`, `Continuous.smul`, `Continuous.sub`, `ContinuousOn.comp`, `ContinuousOn.continuousWithinAt`, `ContinuousOn.div`, `ContinuousWithinAt.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `IsCompact.elim_finite_subcover_image`, `IsCompact.isSeqCompact`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `continuousOn_pi`, `continuous_apply`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `continuous_pi`, `isCompact_univ_pi`, `le_of_tendsto_of_tendsto`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_pi_nhds`

The proof also uses 487 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
