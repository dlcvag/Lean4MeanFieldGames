---
note: "BV-Sobolev-Inequality"
lean_digest: "sha256:3a70cdd1fbe1e27b13cb72967d1a2909c0e9ff7369de62e6de3dc7cd765f1d1a"
---

<!-- generated:start -->
# Proof of Sobolev inequality for BV functions

The record of the Lean proof of [[BV-Sobolev-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_sobolev_inequality`, in `AnalysisBase.BoundedVariation.SobolevInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (69): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Function.mem_support`, `Function.notMem_support`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_le_indicator_of_subset`, `Set.indicator_le_self`, `Set.indicator_of_mem`, `Set.indicator_univ`, `abs_le`, `abs_mul`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add`, `add_le_add_left`, `add_sub_cancel_right`, `add_zero`, `div_eq_mul_inv`, `div_le_iff₀`, `div_le_one`, `div_one`, `div_pos`, `even_two_mul`, `exists_nat_gt`, `inv_mul_le_iff₀`, `inv_nonneg`, `inv_pos`, `inv_pos_of_pos`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `map_sum`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_div_assoc'`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonpos_of_nonneg`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_lt_two`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_one`, `pow_pos`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `tsub_pos_of_lt`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (74): `ContDiff.add`, `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.inv`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiff.sqrt`, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.nonneg_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_eq`, `ContDiffBump.support_normed_eq`, `ContDiffBump.tsupport_eq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.norm_id_le`, `ContinuousLinearMap.opNorm_comp_le`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.exists_bound_of_continuous`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasFDerivAt.comp`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_mul`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.norm_map`, `MeasureTheory.Integrable.integrable_convolution`, `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one`, `OrthonormalBasis.sum_repr`, `Real.norm_eq_abs`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `contDiff_const`, `contDiff_id`, `contDiff_norm_sq`, `dist_zero_right`, `enorm_ne_top`, `fderiv_comp_add_right`, `fderiv_of_notMem_tsupport`, `finrank_euclideanSpace_fin`, `hasFDerivAt_id`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (17): `ENNReal.coe_div`, `ENNReal.coe_natCast`, `ENNReal.coe_ne_top`, `ENNReal.coe_one`, `ENNReal.coe_sub`, `ENNReal.ofReal_add`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `NNReal.HolderConjugate.conjExponent`, `NNReal.coe_nonneg`, `NNReal.conjExponent.eq_1`, `by_contra`, `eq_or_ne`
- Mathlib.Data (6): `Nat.cast_le`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (48): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousOn.integrableOn_compact`, `Measurable.enorm`, `Measurable.indicator`, `MeasurableSet.univ`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.swap`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`, `MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_univ`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_right_eq_self`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_iSup`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measurePreserving_prod_sub`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `measurableSet_ball`
- Mathlib.Order (29): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.eventually_atTop`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_liminf`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_top`, `le_trans`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `subset_refl`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (34): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_smulₛₗ`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.mul_const`, `ENNReal.tendsto_ofReal`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.liminf_eq`, `Filter.Tendsto.mul`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.comp_left`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `closure_mono`, `continuous_const`, `continuous_finsetSum`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tsupport_comp_eq_preimage`, `tsupport_comp_subset`

The proof also uses 616 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
