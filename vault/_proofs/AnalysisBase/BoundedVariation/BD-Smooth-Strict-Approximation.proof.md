---
note: "BD-Smooth-Strict-Approximation"
lean_digest: "sha256:15653954bdf0b058f7ba6a9804bd4a1ed1f281059c905ebd15bba0f68a14b629"
---

<!-- generated:start -->
# Proof of Strict smooth approximation of BD fields

The record of the Lean proof of [[BD-Smooth-Strict-Approximation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bd_smooth_strict_approximation`, in `AnalysisBase.BoundedVariation.DeformationStructure`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Convolution]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[BD-Variation-Lower-Semicontinuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (78): `Finset.mul_sum`, `Finset.prod_eq_zero`, `Finset.prod_nonneg`, `Finset.prod_range_succ`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_product`, `Finset.sum_range_succ`, `Finset.sum_smul`, `Finset.sum_sub_distrib`, `Finset.sum_subset`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.mem_add`, `abs_le`, `abs_of_nonneg`, `add_apply`, `add_le_add`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_iff₀`, `div_nonneg`, `div_one`, `div_pos`, `finsum_congr`, `finsum_eq_sum_of_support_subset`, `le_abs_self`, `map_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pow`, `neg_eq_zero`, `neg_le_abs`, `neg_neg`, `neg_neg_of_pos`, `neg_sq`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_pos`, `smul_apply`, `smul_sub`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_mul`, `sub_neg_eq_add`, `sub_nonneg`, `sub_self`, `sub_zero`, `sum_apply`, `zero_apply`, `zero_le`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (71): `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.contDiffWithinAt`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.normed_neg`, `ContDiffBump.support_normed_eq`, `ContDiffBump.tsupport_normed_eq`, `ContDiffOn.continuousOn`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `EuclideanSpace.norm_eq`, `EuclideanSpace.real_norm_sq_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.convolution`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.convolutionExists_right`, `HasCompactSupport.exists_bound_of_continuous`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.fderiv`, `MeasureTheory.Integrable.integrable_convolution`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.support_convolution_subset_swap`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.proj_apply`, `Real.continuous_sqrt`, `Real.enorm_eq_ofReal`, `Real.norm_eq_abs`, `Real.sqrt_le_one`, `Real.sqrt_mul`, `Real.sqrt_nonneg`, `Real.sqrt_zero`, `Real.sum_mul_le_sqrt_mul_sqrt`, `WithLp.ofLp_sum`, `contDiff_const`, `contDiff_infty`, `contDiff_prod`, `dist_eq_norm`, `dist_zero_right`, `enorm_smul`, `enorm_sum_le`, `fderiv_const_mul`, `fderiv_fun_const`, `fderiv_fun_sum`, `fderiv_mul`, `hasSum_geometric_two'`, `norm_nonneg`, `norm_smul`, `norm_sum_le`, `ofReal_norm`, `support_fderiv_subset`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (9): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`
- Mathlib.Data (14): `Finset.coe_range`, `Finset.mem_range`, `Finset.range_mono`, `Fintype.sum_prod_type`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.trans`, `Set.iUnion_subset`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.subset_inter`, `Set.union_subset`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (83): `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ENNReal.measurable_ofReal`, `IsOpen.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.smul_const`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Integrable.swap`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg_eq_self`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_right_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.measurePreserving_prod_sub`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_mono'`, `integral_smul_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (31): `Filter.Eventually.filter_mono`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.isBounded_ge_of_bot`, `Filter.isBounded_le_of_top`, `Filter.isCobounded_le_of_bot`, `Filter.limsup_le_limsup`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans`, `Monotone.directed_le`, `Set.mem_iUnion`, `bot_le`, `iSup_le`, `le_iSup`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `subset_refl`
- Mathlib.Topology (71): `CompactExhaustion.exists_mem_nhds`, `CompactExhaustion.isCompact`, `Continuous.add`, `Continuous.comp`, `Continuous.mul`, `Continuous.pow`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearMap.ext`, `ContinuousMap.continuous`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.sum_le_tsum`, `ENNReal.tendsto_ofReal`, `ENNReal.tsum_le_tsum`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.limsup_eq`, `Filter.Tendsto.mul_const`, `HasCompactSupport.finset_sum`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.smul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `HasSum.summable`, `HasSum.tsum_eq`, `IsCompact.elim_directed_cover`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.isOpenMap_subtype_val`, `IsOpen.locallyCompactSpace`, `IsOpen.mem_nhdsSet`, `IsOpenMap.image_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.isClosed_cthickening`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_cthickening_of_dist_le`, `Metric.mem_nhds_iff`, `Metric.uniformContinuous_iff`, `Summable.sum_le_tsum`, `closure_minimal`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_pi`, `continuous_snd`, `continuous_subtype_val`, `eventually_nhdsSet_iff_forall`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isCompact_iUnion`, `isOpen_setOfPred_eventually_nhds`, `nhdsSet_mono`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_le_liminf_of_limsup_le`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_add`, `tsupport_fun_zero`, `tsupport_mul_subset_left`, `tsupport_mul_subset_right`, `tsupport_smul_subset_left`

The proof also uses 675 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
