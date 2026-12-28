---
note: "Torus-Sobolev-Translation-Estimate-Top"
lean_digest: "sha256:5687a62090145cc1a3ddd2ab55c12144ff95deef50504d9814e60a2a0f973789"
---

<!-- generated:start -->
# Proof of Translation estimate in the torus Sobolev space at infinity

The record of the Lean proof of [[Torus-Sobolev-Translation-Estimate-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.norm_torusTranslate_value_sub_le_top`, in `AnalysisBase.Sobolev.TorusLipschitz`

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

- [[Torus-Weak-Derivative-Haar-Converse]]
- [[Torus-Weak-Derivative-Translation]]
- [[Ascoli-Arzela]]
- [[Torus-Average-Convolution-Identification]]
- [[Torus-Smooth-Convolution]]
- [[Torus-Sobolev-Graph-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (58): `CharP.cast_eq_zero`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Finset.sum_lt_sum`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `Function.mem_support`, `Int.cast_abs`, `Int.one_le_abs`, `Matrix.empty_add_empty`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_zero`, `map_sum`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `one_smul`, `pow_one`, `pow_pos`, `smul_apply`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (59): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.pow`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.flip_apply`, `ContinuousLinearMap.opNorm_le_bound`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `OrthonormalBasis.sum_repr`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.contDiff_cos`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.exp_lt_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.rpow_zero`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_pi`, `contDiff_piLp_apply`, `dist_eq_norm`, `dist_zero_right`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `lipschitzWith_of_nnnorm_fderiv_le`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sum_le`
- Mathlib.Basic (6): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_one`, `ENNReal.one_ne_top`, `NNReal.coe_le_coe`, `NNReal.coe_sum`, `isEmpty_or_nonempty`
- Mathlib.Data (26): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_eq_empty`, `Finset.univ_nonempty`, `Fintype.card_fin`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.ofPred_forall`, `Set.pi.eq_1`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (94): `AddCircle.measurePreserving_mk`, `BoundedContinuousFunction.coeFn_toLp`, `Continuous.compMeasurePreservingLp`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.compMeasurePreserving.congr_simp`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_le_of_ae_bound`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.eq_of_ae_eq`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_le_lpNorm_exponent_top`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_pos_iff_support_of_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
- Mathlib.Order (27): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.comp`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `Set.mem_Ioo`, `StrictMono.tendsto_atTop`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (60): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.eval_const`, `Continuous.finInsertNth`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.mul`, `Continuous.pow`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousMap.continuous_of_continuous_uncurry`, `Equiv.tsum_eq`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsClosed.inter`, `IsClosed.preimage`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `LipschitzWith.dist_le_mul`, `LipschitzWith.uniformEquicontinuous`, `Metric.mem_closedBall`, `QuotientAddGroup.isOpenQuotientMap_mk`, `UniformEquicontinuous.equicontinuous`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_pi`, `continuous_snd`, `equicontinuous_iff_continuous`, `image_eq_zero_of_notMem_tsupport`, `interior_univ`, `isClosed_iInter`, `isClosed_le`, `isClosed_setOfPred_lipschitzWith`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `tendsto_nhds_unique`, `tsum_congr`, `tsum_eq_single`

The proof also uses 716 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
