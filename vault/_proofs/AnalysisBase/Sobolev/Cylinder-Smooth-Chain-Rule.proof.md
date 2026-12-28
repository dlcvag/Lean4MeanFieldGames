---
note: "Cylinder-Smooth-Chain-Rule"
lean_digest: "sha256:9f09beddbc4dadeaf0b2bca27935000632ee3c40e62b0164a42125b350155142"
---

<!-- generated:start -->
# Proof of The C1 chain rule for weak cylinder derivatives

The record of the Lean proof of [[Cylinder-Smooth-Chain-Rule]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_smooth_chain_rule`, in `AnalysisBase.Sobolev.CylinderDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Cylinder-Weak-Derivatives]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Cylinder-Classical-Spatial-Green]]
- [[Cylinder-Classical-Time-Green]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (88): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_lt_sum`, `Finset.sum_sub_distrib`, `Function.mem_support`, `Function.notMem_support`, `Pi.mul_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_comm`, `add_assoc`, `add_comm`, `add_le_add`, `add_le_add_left`, `add_lt_add_of_lt_of_le`, `add_zero`, `div_eq_div_iff`, `div_eq_mul_inv`, `div_le_iff₀`, `div_lt_div_of_pos_left`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `inv_anti₀`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_nonneg_of_nonneg`, `inv_pos`, `inv_pos_of_pos`, `le_abs_self`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_div_assoc'`, `mul_div_cancel₀`, `mul_inv_rev`, `mul_le_mul'`, `mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_left_comm`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_add_eq_add_sub`, `sub_add_sub_cancel`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_sub_cancel_left`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (76): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.one_rpow`, `ENNReal.rpow_inv_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_le_rpow_of_exponent_le`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `HasCompactSupport.exists_bound_of_continuous`, `HasDerivAt.add`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_mul`, `HasDerivAt.prodMk`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_mul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `PiLp.ext`, `Real.contDiff_cos`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.enorm_eq_ofReal`, `Real.exp_lt_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_of_nonneg`, `Real.pi_pos`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_one_iff_fderiv`, `contDiff_piLp_apply`, `contDiff_snd`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `enorm_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasFDerivAt_prodMk_right`, `lipschitzWith_of_nnnorm_deriv_le`, `norm_add_le`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `ofReal_norm`
- Mathlib.Basic (15): `ENNReal.HolderConjugate.one_le`, `ENNReal.div_pos`, `ENNReal.mul_div_cancel`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (9): `Finset.mem_univ`, `Fintype.card_fin`, `Int.cast_neg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`, `zsmul_eq_mul`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (99): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.mul`, `AEMeasurable.pow_const`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.memLp_of_bilin`, `ENNReal.measurable_ofReal`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.mul`, `Measurable.sub`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.comp_mul_left'`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.integral_comp_mul_left`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.zero_prod`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.sub`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.continuousAt_of_dominated`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_sub_le`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_pos_iff_support_of_nonneg`, `MeasureTheory.integral_prod_mul`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mul_const''`, `MeasureTheory.lintegral_prod_mul`, `MeasureTheory.lintegral_sub_right_eq_self`, `MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_univ`, `MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `measurableSet_Ioo`, `measurable_const`, `measurable_id`, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
- Mathlib.Order (36): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_iff_exists_mem`, `Filter.mp_mem`, `Filter.tendsto_atTop_add_const_right`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_eq`, `LT.lt.trans_le`, `Ne.bot_lt`, `Set.Ioo_eq_empty_of_le`, `Set.Ioo_subset_Icc_self`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt`, `ne_of_gt`, `not_lt_of_ge`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (65): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.const_smul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.dist`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.mul_const`, `ENNReal.continuous_ofReal`, `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.neg`, `HasCompactSupport.of_compactSpace`, `HasCompactSupport.uniformContinuous_of_continuous`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `LipschitzWith.dist_le_mul`, `Metric.closedBall_mem_nhds`, `Metric.eventually_nhds_iff`, `Metric.mem_ball`, `Metric.mem_closedBall_self`, `Metric.uniformContinuous_iff`, `Prod.dist_eq`, `QuotientAddGroup.isOpenQuotientMap_mk`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_self`, `eventually_nhdsWithin_iff`, `ge_mem_nhds`, `gt_mem_nhds`, `interior_univ`, `isCompact_univ`, `isCompact_univ_pi`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_inv_atTop_zero`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 719 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
