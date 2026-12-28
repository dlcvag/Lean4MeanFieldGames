---
note: "Torus-Lipschitz-Chain-Rule"
lean_digest: "sha256:02a1cc4ee5a2d3efc565794439418d72f6f8a7941be0db241d5706aa6ef54783"
---

<!-- generated:start -->
# Proof of The Lipschitz chain rule in torus Sobolev spaces

The record of the Lean proof of [[Torus-Lipschitz-Chain-Rule]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_lipschitz_chain_rule`, in `AnalysisBase.Sobolev.TorusChainRule`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Sobolev-Space]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Average-Convolution-Identification]]
- [[Torus-C1-Cell-Integration-By-Parts]]
- [[Torus-Smooth-Convolution]]
- [[Torus-Sobolev-Completeness]]
- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Weak-Derivative-Haar-Converse]]
- [[Torus-Weak-Derivative-Translation]]
- [[Torus-Weak-Gradient-Zero-On-Null-Preimage]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (57): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_lt_sum`, `Finset.sum_sub_distrib`, `Int.cast_abs`, `Int.one_le_abs`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_one`, `inv_inv`, `inv_ne_zero`, `inv_nonneg`, `le_abs_self`, `map_add`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `smul_apply`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`
- Mathlib.Analysis (74): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.flip_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.sub`, `HasDerivAt.tendsto_slope_zero`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LipschitzWith.ae_differentiableAt_real`, `LipschitzWith.norm_sub_le`, `LipschitzWith.sub`, `PiLp.ext`, `Real.contDiff_cos`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.exp_lt_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_of_nonneg`, `Real.pi_pos`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_one_iff_deriv`, `contDiff_pi`, `contDiff_piLp_apply`, `deriv_sub_const`, `fderiv_comp_add_right`, `fderiv_fun_const`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `lipschitzWith_of_nnnorm_deriv_le`, `measurable_deriv`, `norm_deriv_le_of_lipschitz`, `norm_mul`, `norm_nonneg`, `norm_zero`, `ofReal_norm`, `tendsto_iff_norm_sub_tendsto_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Basic (6): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_one`, `ENNReal.one_ne_top`, `NNReal.coe_nonneg`, `isEmpty_or_nonempty`
- Mathlib.Data (25): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Fintype.card_fin`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.pi.eq_1`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (116): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `IsOpen.measurableSet`, `LipschitzWith.coeFn_compLp`, `LipschitzWith.comp_memLp`, `LipschitzWith.continuous_compLp`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi'`, `MeasureTheory.AEEqFun.coeFn_zero_eq`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurableAtFilter`, `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.compMeasurePreserving.congr_simp`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`, `MeasureTheory.UnifIntegrable.ae_mono`, `MeasureTheory.UnifTight.exists_measurableSet_indicator`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.mem_ae_iff`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.tendstoInMeasure_of_tendsto_Lp`, `MeasureTheory.tendsto_Lp_finite_of_tendsto_ae`, `MeasureTheory.tendsto_Lp_of_tendsto_ae`, `MeasureTheory.unifIntegrable_const`, `MeasureTheory.unifTight_const`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
- Mathlib.Order (31): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `Set.mem_Ioo`, `StrictMono.tendsto_atTop`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (58): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.mul`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousMap.continuous_of_continuous_uncurry`, `Equiv.tsum_eq`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.mul_const`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsClosed.mem_of_tendsto`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `LipschitzWith.const`, `LipschitzWith.continuous`, `QuotientAddGroup.isOpenQuotientMap_mk`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `interior_univ`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `squeeze_zero`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_pi_nhds`, `tendsto_subtype_rng`, `tsum_congr`, `tsum_eq_single`

The proof also uses 750 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
