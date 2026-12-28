---
note: "BV-Loc-Structure-Theorem"
lean_digest: "sha256:093917730cb7efc8875a12f8d7ba618b97bec108a920ef168149fc12d266bc80"
---

<!-- generated:start -->
# Proof of Structure theorem for functions of locally bounded variation

The record of the Lean proof of [[BV-Loc-Structure-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bvLoc_iff_memBV`, in `AnalysisBase.BoundedVariation.StructureTheorem`
- `AnalysisBase.BoundedVariation.bvLoc_structure`, in `AnalysisBase.BoundedVariation.StructureTheorem`
- `AnalysisBase.BoundedVariation.bvLoc_structure_unique`, in `AnalysisBase.BoundedVariation.StructureTheorem`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

- [[Riesz-Representation-Locally-Bounded]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (100): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Function.mem_support`, `Pi.add_apply`, `Pi.smul_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Submodule.coe_add`, `Submodule.coe_smul`, `Submodule.coe_sub`, `abs_add_le`, `abs_add_three`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos`, `abs_sub`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_le_add`, `add_le_add_right`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `conj_trivial`, `div_eq_inv_mul`, `div_eq_mul_inv`, `div_le_div_iff₀`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `exists_nat_gt`, `exists_nat_one_div_lt`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_one`, `inv_zero`, `le_abs_self`, `le_of_forall_pos_le_add`, `map_add`, `map_sub`, `mul_add`, `mul_comm`, `mul_div_assoc`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_le_of_le_one_right`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_sub`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_le_pow_iff_left₀`, `pow_le_pow_left₀`, `smul_apply`, `smul_eq_mul`, `smul_sub`, `smul_zero`, `sq_nonneg`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_ne_zero_of_ne`, `sub_nonneg`, `sub_pos_of_lt`, `sub_self`, `two_ne_zero`, `zero_add`, `zero_apply`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (44): `ContDiff.add`, `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.smul`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `Real.norm_eq_abs`, `UniformContinuous.exists_contDiff_dist_le`, `contDiff_const`, `continuous_norm`, `dist_eq_norm`, `enorm_ne_top`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `fderiv_of_notMem_tsupport`, `inner_add_left`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `norm_add_le`, `norm_inner_le_norm`, `norm_inv`, `norm_le_insert'`, `norm_le_norm_add_norm_sub'`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_sub_le_norm_sub_add_norm_sub`, `norm_sub_rev`, `norm_sub_sq_real`, `norm_zero`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (10): `DFunLike.ext`, `ENNReal.lt_iff_exists_real_btwn`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_nonneg`
- Mathlib.Data (19): `Nat.cast_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_mono`, `Set.inter_eq_right`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.preimage_mono`, `Set.subset_inter`, `Set.union_self`, `Set.union_subset_union`, `Subtype.coe_image_subset`, `Subtype.coe_preimage_self`, `Subtype.image_preimage_coe`, `Subtype.range_coe`, `Subtype.val_injective`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (3): `Equiv.injective`, `Function.Injective.extend_apply`, `Function.extend_apply'`
- Mathlib.MeasureTheory (62): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `IsCompact.measurableSet`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `MeasurableEmbedding.ae_map_iff`, `MeasurableEmbedding.aestronglyMeasurable_map_iff`, `MeasurableEmbedding.comap_apply`, `MeasurableEmbedding.integrable_map_iff`, `MeasurableEmbedding.integral_map`, `MeasurableEmbedding.map_apply`, `MeasurableEmbedding.map_comap`, `MeasurableEmbedding.subtype_coe`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.inner`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.integrableOn_of_bounded`, `MeasureTheory.Measure.restrict_eq_self_of_ae_mem`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_indicator_const`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Set.measure_eq_iInf_isOpen`
- Mathlib.Order (39): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.compl_univ`, `eq_or_lt_of_le`, `iInf_congr`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_forall_lt`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`, `not_le`, `subset_rfl`
- Mathlib.Topology (68): `CompactlySupportedContinuousMap.coe_add`, `CompactlySupportedContinuousMap.hasCompactSupport`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.inv₀`, `Continuous.max`, `Continuous.smul`, `Continuous.uniformContinuous_of_tendsto_cocompact`, `ContinuousAt.congr`, `ContinuousMap.continuous`, `HasCompactSupport.extend_zero`, `HasCompactSupport.intro`, `HasCompactSupport.isCompact`, `HasCompactSupport.is_zero_at_infty`, `HasCompactSupport.smul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.tsupport_extend_zero_subset`, `IsClosed.preimage`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.union`, `IsOpen.inter`, `IsOpen.isOpenEmbedding_subtypeVal`, `IsOpen.locallyCompactSpace`, `IsOpen.mem_nhds`, `IsOpen.mem_nhdsSet`, `IsOpen.preimage`, `Metric.ball_mem_nhds`, `Metric.cauchySeq_iff`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `Topology.IsEmbedding.isCompact_iff`, `Topology.IsEmbedding.subtypeVal`, `Topology.IsOpenEmbedding.continuousAt_iff`, `Topology.IsOpenEmbedding.isOpenMap`, `cauchySeq_tendsto_of_complete`, `closure_minimal`, `closure_mono`, `continuousAt_const`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_subtype_val`, `exists_compact_between`, `exists_compact_superset`, `exists_continuousMap_one_of_isCompact_subset_isOpen`, `exists_isOpen_superset_and_isCompact_closure`, `exists_open_between_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `isClosed_closure`, `isClosed_tsupport`, `isOpen_interior`, `mem_nhdsWithin_of_mem_nhds`, `subset_closure`, `subset_tsupport`, `tsupport_add`, `tsupport_comp_subset`, `tsupport_neg`, `tsupport_smul_subset_left`, `tsupport_smul_subset_right`

The proof also uses 610 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
