---
note: "Area-Formula-Multiplicity"
lean_digest: "sha256:223931244ef7cbb0d7e7b8cf89c92cea46c1108fe0b8f07a5ca2dd4aaf1d22c5"
---

<!-- generated:start -->
# Proof of The area formula with multiplicity for Lipschitz maps

The record of the Lean proof of [[Area-Formula-Multiplicity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.area_formula_with_multiplicity`, in `AnalysisBase.GeometricMeasure.AreaFormulaMultiplicity`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Hausdorff-Measure-Zero-Is-Counting]]
- [[Lipschitz-Image-Multiplicity]]
- [[Borel-Decomposition-Injective-Derivative]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (57): `Even.pow_nonneg`, `Fin.sum_univ_add`, `Finset.sum_congr`, `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.sum_map`, `LinearMap.ext`, `LinearMap.ext_ring`, `LinearMap.ker_eq_bot`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_pos`, `add_sub_cancel`, `add_zero`, `div_le_one`, `div_one`, `div_pos`, `even_two_mul`, `exists_nat_gt`, `injective_iff_map_eq_zero`, `inv_mul_cancel₀`, `le_of_mul_le_mul_right`, `le_of_sq_le_sq`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_pow`, `nonpos_iff_eq_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `pow_le_pow_left₀`, `pow_nonneg`, `pow_one`, `pow_pos`, `pow_succ`, `smul_apply`, `smul_eq_zero`, `smul_right_injective`, `smul_zero`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_pow`
- Mathlib.Analysis (54): `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_sq_eq`, `HasFDerivAt.comp`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `LinearMap.adjoint_adjoint`, `LinearMap.adjoint_inner_left`, `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`, `LinearMap.normDet_comp_of_finrank_eq`, `LinearMap.normDet_eq_abs_det`, `LinearMap.normDet_eq_zero_iff_ker_ne_bot`, `LinearMap.normDet_ne_zero_tfae`, `LinearMap.normDet_nonneg`, `LinearMap.normDet_sq`, `LipschitzWith.ae_differentiableAt`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `dist_eq_norm`, `dist_zero_right`, `ext_inner_right`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `inner_add_right`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_smul_right`, `inner_sub_right`, `inner_zero_left`, `measurableSet_of_differentiableAt`, `measurable_fderiv`, `norm_add_sq_real`, `norm_fderiv_le_of_lipschitz`, `norm_inv`, `norm_mul`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `real_inner_smul_right`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (13): `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_zero`, `ENat.toENNReal_one`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Set.not_finite`
- Mathlib.Data (30): `Fin.append_left`, `Fin.append_right`, `Finset.subset_univ`, `Fintype.card_fin`, `Function.Injective.injOn`, `Int.cast_one`, `List.TFAE.out`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.encard_eq_coe_toFinset_card`, `Set.Infinite.encard_eq`, `Set.InjOn.mono`, `Set.disjoint_of_subset_right`, `Set.encard_singleton`, `Set.eq_empty_of_forall_notMem`, `Set.ext`, `Set.iUnion_inter`, `Set.image_congr`, `Set.image_iUnion`, `Set.image_image`, `Set.inter_iUnion`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_image_of_mem`, `Set.mem_inter_iff`, `Set.union_inter_distrib_right`, `Set.univ_inter`, `eq_intCast`, `eq_natCast`
- Mathlib.Geometry (2): `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, `MeasureTheory.Measure.euclideanHausdorffMeasure_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (9): `LinearMap.det_ring`, `LinearMap.det_smul`, `LinearMap.det_toMatrix`, `LinearMap.toMatrix_comp`, `LinearMap.toMatrix_one`, `LinearMap.toSpanSingleton_apply`, `Matrix.det_one_add_mul_comm`, `Module.finrank_pos_iff_exists_ne_zero`, `Module.finrank_self`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (37): `AEMeasurable.indicator₀`, `Continuous.measurable`, `IsOpen.measurableSet`, `Measurable.comp`, `MeasurableSet.diff`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Measure.count_apply_finite`, `MeasureTheory.Measure.count_apply_infinite`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`, `MeasureTheory.NullMeasurableSet.of_null`, `MeasureTheory.ae_eq_set`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_eq_zero_iff'`, `MeasureTheory.lintegral_iUnion`, `MeasureTheory.lintegral_indicator_const₀`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.lintegral_union`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_iUnion`, `MeasureTheory.measure_iUnion_null`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union`, `MeasureTheory.measure_union_le`, `MeasureTheory.setLIntegral_congr`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_mono'`, `Metric.measure_ball_pos`, `aemeasurable_const`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (26): `Disjoint.mono`, `Disjoint.mono_left`, `Eq.le`, `Filter.Eventually.mono`, `Filter.EventuallyEqSet.symm`, `Filter.EventuallyEqSet.trans`, `Filter.eventuallyEqSet_iff`, `Filter.mp_mem`, `Filter.univ_mem'`, `Fin.natAdd_injective`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.disjoint_sdiff_right`, `Set.inter_union_sdiff`, `Set.mem_iUnion`, `bot_le`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`, `ne_of_gt`
- Mathlib.Topology (9): `ENNReal.Tendsto.const_mul`, `ENNReal.tendsto_ofReal`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.isOpen_ball`, `Metric.mem_ball`, `ge_of_tendsto'`, `tsum_congr`
- TauCeti.Analysis (1): `ContinuousLinearMap.continuous_normDet`
- TauCeti.MeasureTheory (2): `LipschitzOnWith.euclideanHausdorffMeasure_image_le`, `MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image`

The proof also uses 657 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
