---
note: "BV-Smooth-Strict-Approximation"
lean_digest: "sha256:1e5aba895c8f49fa5fecee0fc2f8d11a1b982421d216c80360e44d4163bac38f"
---

<!-- generated:start -->
# Proof of Strict smooth approximation of BV functions

The record of the Lean proof of [[BV-Smooth-Strict-Approximation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.smooth_strict_approximation`, in `AnalysisBase.BoundedVariation.SmoothVariation`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (69): `Finset.mul_sum`, `Finset.prod_eq_zero`, `Finset.prod_nonneg`, `Finset.prod_range_succ`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_range_succ`, `Finset.sum_sub_distrib`, `Finset.sum_subset`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.mem_add`, `abs_inv`, `abs_le`, `abs_of_nonneg`, `abs_of_pos`, `add_apply`, `add_le_add`, `add_pos'`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_iff₀`, `div_nonneg`, `div_one`, `div_pos`, `finsum_eq_sum_of_support_subset`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_nonneg`, `le_abs_self`, `map_sum`, `map_zero`, `mul_add`, `mul_comm`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_sub`, `neg_le_abs`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_mul`, `sub_neg_eq_add`, `sub_nonneg`, `sub_self`, `sub_zero`, `sum_apply`, `zero_apply`, `zero_le`
- Mathlib.Analysis (69): `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.contDiffWithinAt`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.normed_neg`, `ContDiffBump.support_normed_eq`, `ContDiffBump.tsupport_normed_eq`, `ContDiffOn.continuousOn`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.convolution`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.convolutionExists_right`, `HasCompactSupport.exists_bound_of_continuous`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.comp`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `MeasureTheory.Integrable.integrable_convolution`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.convolution_lsmul`, `MeasureTheory.support_convolution_subset_swap`, `OrthonormalBasis.sum_repr`, `PiLp.ext`, `Real.enorm_eq_ofReal`, `contDiff_const`, `contDiff_prod`, `dist_eq_norm`, `dist_zero_right`, `enorm_le_iff_norm_le`, `enorm_mul`, `enorm_sum_le`, `fderiv_const_apply`, `fderiv_fun_const`, `fderiv_fun_mul`, `fderiv_fun_sum`, `fderiv_of_notMem_tsupport`, `hasSum_geometric_two'`, `norm_nonneg`, `norm_smul`, `norm_sum_le`, `ofReal_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (10): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`, `by_contra`
- Mathlib.Data (12): `Finset.coe_range`, `Finset.mem_range`, `Finset.range_mono`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.trans`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.subset_inter`, `Set.union_subset`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (86): `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.measurable`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ENNReal.measurable_ofReal`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.swap`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg_eq_self`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_right_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.lintegral_tsum`, `MeasureTheory.measurePreserving_prod_sub`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.tendsto_integral_of_L1`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (34): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.isBounded_ge_of_bot`, `Filter.isBounded_le_of_top`, `Filter.isCobounded_ge_of_top`, `Filter.isCobounded_le_of_bot`, `Filter.liminf_le_liminf`, `Filter.limsup_le_limsup`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Monotone.directed_le`, `Set.mem_iUnion`, `bot_le`, `iSup_le`, `le_iSup`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (75): `CompactExhaustion.exists_mem_nhds`, `CompactExhaustion.isCompact`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearMap.ext`, `ContinuousMap.continuous`, `ENNReal.Tendsto.const_mul`, `ENNReal.continuous_ofReal`, `ENNReal.ofReal_tsum_of_nonneg`, `ENNReal.sum_le_tsum`, `ENNReal.tendsto_ofReal`, `ENNReal.tsum_le_tsum`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.liminf_eq`, `Filter.Tendsto.limsup_eq`, `Filter.Tendsto.mul_const`, `FiniteDimensional.complete`, `HasCompactSupport.finset_sum`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_right`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.smul_left`, `HasCompactSupport.smul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `HasSum.summable`, `HasSum.tsum_eq`, `IsCompact.elim_directed_cover`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.isOpenMap_subtype_val`, `IsOpen.locallyCompactSpace`, `IsOpen.mem_nhdsSet`, `IsOpenMap.image_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.isClosed_cthickening`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_cthickening_of_dist_le`, `Metric.mem_nhds_iff`, `Metric.uniformContinuous_iff`, `Summable.sum_le_tsum`, `closure_minimal`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_snd`, `continuous_subtype_val`, `eventually_nhdsSet_iff_forall`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isOpen_setOfPred_eventually_nhds`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_le_liminf_of_limsup_le`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_add`, `tsupport_comp_subset`, `tsupport_fun_zero`, `tsupport_mul_subset_left`, `tsupport_smul_subset_left`, `tsupport_smul_subset_right`

The proof also uses 681 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
