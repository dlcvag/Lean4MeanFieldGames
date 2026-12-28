---
note: "Torus-Sobolev-Embedding-One-Dimensional"
lean_digest: "sha256:1d952a79c825d64d7ee76e5d10ab5d6b69e7d1b245912d37f4dfa0963d15cbcb"
---

<!-- generated:start -->
# Proof of One-dimensional torus Sobolev embedding into $L^\infty$

The record of the Lean proof of [[Torus-Sobolev-Embedding-One-Dimensional]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.torus_sobolev_embedding_dim_one`, in `AnalysisBase.Sobolev.TorusSobolevEmbedding`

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
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Weak-Derivative]]

## Theorems used in the proof

- [[Torus-Weak-Derivative-Haar-Converse]]
- [[Torus-Weak-Derivative-Translation]]
- [[Torus-Average-Convolution-Identification]]
- [[Torus-Smooth-Convolution]]
- [[Torus-Sobolev-Graph-Characterization]]
- [[Torus-Sobolev-Graph-Norm]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (52): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_lt_sum`, `Finset.sum_sub_distrib`, `Int.cast_abs`, `Int.one_le_abs`, `Pi.add_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Pi.smul_apply`, `Pi.sub_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_le_add`, `add_sub_cancel_right`, `add_zero`, `div_pos`, `inv_zero`, `mul_comm`, `mul_div_cancel₀`, `mul_le_mul'`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `one_smul`, `pow_one`, `smul_apply`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_nonpos`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`
- Mathlib.Analysis (60): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.differentiable_one`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.smul`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.flip_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_zero`, `Filter.Tendsto.norm`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.ext`, `PiLp.single_eq_same`, `Real.contDiff_cos`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.exp_lt_one_iff`, `Real.exp_pos`, `Real.exp_zero`, `Real.pi_pos`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_pi`, `contDiff_piLp_apply`, `dist_eq_norm`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `norm_nonneg`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (11): `ENNReal.HolderConjugate.one_le`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofReal`, `isEmpty_or_nonempty`
- Mathlib.Data (25): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Fintype.card_fin`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.pi.eq_1`, `Set.univ_inter`, `zsmul_eq_mul`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (2): `Equiv.injective`, `Equiv.piUnique_symm_apply`
- Mathlib.MeasureTheory (108): `AddCircle.measurePreserving_mk`, `Continuous.compMeasurePreservingLp`, `Continuous.integrableOn_Icc`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.lpPairing_eq_integral`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi'`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.ae_eq_of_forall_setIntegral_eq`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.compMeasurePreserving.congr_simp`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.prod_mono`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_smul`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.measurePreserving_piUnique`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `Real.volume_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurable_subtype_coe`, `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`
- Mathlib.Order (32): `Eq.trans_le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc`, `Set.mem_Ioc`, `Set.mem_Ioo`, `le_min`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_le`, `min_le_left`, `min_le_right`
- Mathlib.Topology (54): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.mul`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousMap.continuous_of_continuous_uncurry`, `Equiv.tsum_eq`, `Filter.Tendsto.cauchySeq`, `Filter.Tendsto.mul`, `Filter.Tendsto.prodMk_nhds`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `Metric.cauchySeq_iff`, `QuotientAddGroup.isOpenQuotientMap_mk`, `cauchySeq_tendsto_of_complete`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `interior_univ`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `le_of_tendsto_of_tendsto`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_pi_nhds`, `tendsto_subtype_rng`, `tsum_congr`, `tsum_eq_single`

The proof also uses 740 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
