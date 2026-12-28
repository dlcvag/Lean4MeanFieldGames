---
note: "Surface-Measure-Euclidean-Hausdorff"
lean_digest: "sha256:1561e25cb0d98f3e77ab6ed09c92a21b2908675a204adb7e05f15a14e5e397eb"
---

<!-- generated:start -->
# Proof of The surface measure is the Euclidean Hausdorff measure

The record of the Lean proof of [[Surface-Measure-Euclidean-Hausdorff]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.surfaceHausdorff_eq_euclideanHausdorffMeasure`, in `AnalysisBase.Domains.LipschitzArea`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (75): `CharP.cast_eq_zero`, `Finset.prod_congr`, `Finset.prod_const`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `NeZero.pos`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_pos`, `abs_sub`, `add_le_add`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `bot_eq_zero'`, `div_eq_mul_inv`, `div_one`, `div_pos`, `half_pos`, `map_add`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_div_cancel_left₀`, `mul_eq_zero`, `mul_ite`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_add_cancel`, `neg_eq_zero`, `neg_neg`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_le_pow_left'`, `pow_le_pow_left₀`, `pow_ne_zero`, `pow_nonneg`, `pow_one`, `pow_pos`, `pow_zero`, `smul_eq_mul`, `sq_abs`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_self`, `sub_smul`, `sub_sub_cancel`, `sub_zero`, `two_mul`, `two_smul`, `zero_add`, `zero_div`, `zero_le`, `zero_le_three`, `zero_le_two`, `zero_lt_one`, `zero_lt_two`
- Mathlib.Analysis (32): `ENNReal.rpow_natCast`, `ENNReal.zero_rpow_of_pos`, `EuclideanSpace.inner_single_right`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.single_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.Gamma_one`, `Real.Gamma_pos_of_pos`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.sqrt_pos`, `dist_eq_norm`, `dist_zero_right`, `finrank_euclideanSpace_fin`, `inner_smul_right`, `inner_sub_left`, `norm_add_sq_real`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_sq_real`, `norm_zero`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Basic (34): `Countable.exists_injective_nat`, `ENNReal.coe_ne_zero`, `ENNReal.coe_pos`, `ENNReal.div_le_div_right`, `ENNReal.div_le_iff`, `ENNReal.div_mul_cancel`, `ENNReal.div_ne_top`, `ENNReal.div_ne_zero`, `ENNReal.inv_pow`, `ENNReal.le_of_forall_pos_le_add`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_left_inj`, `ENNReal.mul_top`, `ENNReal.ofNat_lt_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_toReal`, `ENNReal.pow_le_pow_left`, `ENNReal.pow_lt_top`, `ENNReal.pow_ne_top`, `ENNReal.smul_def`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `ENNReal.top_div_of_ne_top`, `ENNReal.top_pow`, `ENNReal.zero_div`, `eq_or_ne`
- Mathlib.Data (19): `Fin.cons_succ`, `Fin.cons_zero`, `Fin.insertNthEquiv_zero`, `Finset.univ_eq_empty`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.Nonempty.mono`, `Set.Subset.rfl`, `Set.ext`, `Set.iUnion_subset`, `Set.mem_image`, `Set.mem_preimage`, `Set.not_nonempty_iff_eq_empty`, `Set.subset_univ`, `Subtype.coe_ne_coe`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.measure_preimage`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.symm`, `MeasureTheory.MeasurePreserving.trans`
- Mathlib.Geometry (4): `EuclideanSpace.euclideanHausdorffMeasure_eq_volume`, `MeasureTheory.Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero`, `MeasureTheory.Measure.euclideanHausdorffMeasure_def`, `MeasureTheory.Measure.euclideanHausdorffMeasure_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (58): `Continuous.measurable`, `ENNReal.measurable_ofReal`, `EuclideanSpace.volume_ball`, `EuclideanSpace.volume_closedBall`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `IsClosed.nullMeasurableSet`, `IsCompact.measure_lt_top`, `IsOpen.measure_pos`, `LinearIsometryEquiv.measurePreserving`, `Measurable.comp`, `Measurable.div_const`, `Measurable.indicator`, `Measurable.lintegral_prod_left'`, `Measurable.prodMk`, `MeasurableEquiv.piFinSuccAbove_symm_apply`, `MeasurableEquiv.symm_apply_apply`, `MeasurableEquiv.trans_apply`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.preimage`, `MeasurableSet.univ`, `MeasureTheory.Measure.addHaar_ball_of_pos`, `MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.hausdorffMeasure.congr_simp`, `MeasureTheory.Measure.hausdorffMeasure_apply`, `MeasureTheory.Measure.hausdorffMeasure_zero_singleton`, `MeasureTheory.Measure.isAddLeftInvariant_eq_smul`, `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.Measure.pi_univ`, `MeasureTheory.Measure.prod_apply_symm`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.NullMeasurableSet.congr`, `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`, `MeasureTheory.NullMeasurableSet.preimage`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_iff`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_iUnion`, `MeasureTheory.measure_iUnion_le`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_univ_of_isAddLeftInvariant`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Metric.measure_ball_pos`, `Real.volume_Icc`, `measurableSet_closedBall`, `measurableSet_le`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (46): `Filter.Eventually.frequently`, `Filter.EventuallyEqSet.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_Icc`, `Set.mem_iUnion`, `bot_le`, `ciSup_const`, `csInf_le`, `iInf_congr_Prop`, `iInf_le`, `iInf_lt_iff`, `iInf₂_le_of_le`, `iSup_congr_Prop`, `iSup_of_empty'`, `iSup₂_le`, `le_antisymm`, `le_csSup`, `le_iInf`, `le_iSup_of_le`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_irrefl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne'`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `max_eq_left`, `max_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt_of_ge`, `sSup_empty`
- Mathlib.Topology (44): `Bornology.IsBounded.bddAbove`, `Bornology.IsBounded.bddBelow`, `Bornology.IsBounded.closure`, `Continuous.const_add`, `Continuous.fun_smul`, `ENNReal.le_tsum`, `ENNReal.summable`, `ENNReal.tsum_comm`, `ENNReal.tsum_le_tsum`, `ENNReal.tsum_mul_left`, `ENNReal.tsum_mul_right`, `IsClosed.csInf_mem`, `IsClosed.csSup_mem`, `IsClosed.preimage`, `Metric.ball_subset_closedBall`, `Metric.ball_subset_interior_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closedBall_subset_closedBall`, `Metric.diam_nonneg`, `Metric.dist_le_diam_of_mem`, `Metric.ediam_closure`, `Metric.ediam_empty`, `Metric.ediam_le`, `Metric.ediam_mono`, `Metric.isBounded_iff_ediam_ne_top`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_closedBall`, `Metric.nonempty_ball`, `Set.PairwiseDisjoint.countable_of_nonempty_interior`, `continuous_abs`, `continuous_const`, `continuous_id'`, `dist_nonneg`, `dist_self`, `edist_dist`, `isClosed_closure`, `self_mem_nhdsWithin`, `subset_closure`, `tsum_congr`, `tsum_even_add_odd`, `tsum_ite_eq'`

The proof also uses 744 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
