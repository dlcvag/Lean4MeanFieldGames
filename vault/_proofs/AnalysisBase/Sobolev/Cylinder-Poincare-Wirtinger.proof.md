---
note: "Cylinder-Poincare-Wirtinger"
lean_digest: "sha256:c53945d7925f25cf2e67561ff6510dc5049078a931140082d0124d2bc21046db"
---

<!-- generated:start -->
# Proof of Space-time Poincaré–Wirtinger inequality on the cylinder

The record of the Lean proof of [[Cylinder-Poincare-Wirtinger]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.cylinder_poincare_wirtinger`, in `AnalysisBase.Sobolev.CylinderPoincare`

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
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Cylinder-Sobolev-Space]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Cylinder-Initial-Trace]]
- [[Mathlib-Integrable]]
- [[Cylinder-Weak-Derivatives]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

- [[Cylinder-Time-Integral-Slice-Bound]]
- [[Cylinder-Time-Integral-Slice-In-Lp]]
- [[Cylinder-Spatial-Poincare-Wirtinger]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (60): `Int.cast_abs`, `Int.one_le_abs`, `LinearMap.mem_ker`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Submodule.mem_iInf`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_sub_comm`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_le_add`, `add_sub_cancel`, `add_sub_cancel_right`, `add_zero`, `div_one`, `eq_neg_iff_add_eq_zero`, `eq_neg_of_add_eq_zero_left`, `inv_le_one_of_one_le₀`, `inv_mul_cancel_left₀`, `inv_nonneg`, `inv_nonneg_of_nonneg`, `inv_one`, `inv_zero`, `le_abs_self`, `le_add_self`, `le_mul_of_one_le_left'`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_one`, `mul_sub`, `neg_eq_zero`, `neg_neg`, `neg_zero`, `one_div`, `one_mul`, `one_smul`, `pow_one`, `self_le_add_right`, `smul_eq_mul`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_le`, `zero_sub`
- Mathlib.Analysis (46): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.toReal_rpow`, `HasCompactSupport.exists_bound_of_continuous`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `HasStrictDerivAt.hasDerivAt`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.ext`, `Real.enorm_eq_ofReal`, `Real.norm_of_nonneg`, `Real.rpow_zero`, `UnitAddTorus.integral_preimage`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_one_iff_deriv`, `contDiff_snd`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_mul`, `norm_neg`, `norm_nonneg`
- Mathlib.Basic (14): `ENNReal.HolderConjugate.one_le`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_inv`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `eq_or_ne`, `isEmpty_or_nonempty`
- Mathlib.Data (19): `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.finite_univ`, `Set.inter_eq_left`, `Set.mem_inter_iff`, `Set.mem_pi`, `Set.mem_univ`, `Set.pi.eq_1`, `Set.univ_inter`, `Set.univ_prod_univ`, `zsmul_eq_mul`
- Mathlib.Dynamics (5): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (161): `AbsolutelyContinuousOnInterval.congr`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `AbsolutelyContinuousOnInterval.symm`, `AddCircle.measurePreserving_mk`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Continuous.memLp_top_of_hasCompactSupport`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.memLp_of_bilin`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `IsOpen.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.subtype_coe`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.univ`, `MeasurableSet.univ_pi'`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.neg`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.AEStronglyMeasurable.smul_measure`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.comp_snd`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_of_top_left`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.Ioo_ae_eq_Ioc`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.map_snd_prod`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.zero_prod`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.eq_1`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.MemLp.toLp_congr`, `MeasureTheory.MemLp.toLp_sub`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.QuasiMeasurePreserving.prodMap`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_zero_iff`, `MeasureTheory.eLpNorm_eq_zero_of_ae_zero`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_map_measure`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_smul_measure_of_ne_zero`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.sub_ae_eq_zero`, `MeasureTheory.volume_pi`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `Real.volume_Ioo`, `Real.volume_real_Ioo`, `generateFrom_prod`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_const`, `intervalIntegral.integral_hasStrictDerivAt_right`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `isPiSystem_prod`, `map_comap_subtype_coe`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_lt`, `measurableSet_uIoc`, `measurable_fst`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (44): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEqSet.symm`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Icc_subset_Icc`, `Set.Ioo_eq_empty_of_le`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Ioi`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.right_mem_uIcc`, `Set.uIcc_of_le`, `Set.uIcc_subset_uIcc`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `le_min`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_le`, `min_le_left`, `min_le_right`
- Mathlib.Topology (31): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.finset_inf'_apply`, `Continuous.min`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `Equiv.tsum_eq`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsOpen.mem_nhds`, `continuous_abs`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `isOpen_lt`, `isOpen_set_pi`, `tsum_congr`, `tsum_eq_single`, `tsum_zero`

The proof also uses 656 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
