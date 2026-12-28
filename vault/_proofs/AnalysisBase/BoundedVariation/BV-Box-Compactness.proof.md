---
note: "BV-Box-Compactness"
lean_digest: "sha256:966a696e31bdd63422d1e3e8d457fd818db20b06d64600749dc2e5836740eb9f"
---

<!-- generated:start -->
# Proof of Compactness of BV functions on an open box

The record of the Lean proof of [[BV-Box-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.bv_box_compactness`, in `AnalysisBase.BoundedVariation.BoxCompactness`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[BV-Local-Compactness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (76): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_single`, `Finset.sum_le_sum`, `Finset.sum_neg_distrib`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_le_indicator_of_subset`, `Set.indicator_le_self`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_div`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `add_halves`, `add_le_add`, `add_nonneg`, `add_sub_cancel_right`, `add_zero`, `div_le_iff₀`, `div_le_one`, `div_mul_eq_mul_div`, `div_pos`, `even_two_mul`, `exists_nat_ge`, `half_pos`, `le_abs_self`, `le_add_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `le_self_add`, `lt_add_one`, `map_neg`, `mul_comm`, `mul_div_cancel_right₀`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_sub`, `neg_abs_le`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_sub`, `one_apply_eq_self`, `one_div_le_one_div_of_le`, `one_div_lt`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_pos`, `smul_eq_mul`, `smul_neg`, `sq_abs`, `sq_nonneg`, `sub_add_cancel`, `sub_div`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `zero_apply`, `zero_le`, `zero_smul`
- Mathlib.Analysis (57): `Bornology.IsBounded.exists_norm_le`, `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.smul`, `ContDiff.sqrt`, `ContDiff.sub`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.basisFun_apply`, `HasCompactSupport.fderiv_apply`, `HasDerivAt.congr_simp`, `HasDerivAt.const_sub`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasDerivAt`, `HasFDerivAt.sub_const`, `MeasureTheory.MemLp.exist_eLpNorm_sub_le`, `OrthonormalBasis.sum_repr`, `PiLp.add_apply`, `PiLp.continuous_apply`, `PiLp.norm_single`, `PiLp.single_eq_of_ne'`, `PiLp.single_eq_same`, `PiLp.smul_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_le_sqrt`, `Real.sqrt_pos`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `contDiff_const`, `contDiff_id`, `dist_zero_right`, `enorm_add_le`, `enorm_neg`, `enorm_zero`, `fderiv_fun_const`, `fderiv_fun_neg`, `fderiv_of_notMem_tsupport`, `hasDerivAt_id`, `hasFDerivAt_id`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sum_le`
- Mathlib.Basic (12): `ENNReal.add_lt_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_add_le`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`
- Mathlib.Data (24): `Finset.exists_min_image`, `Finset.induction_on`, `Finset.mem_insert`, `Finset.mem_univ`, `Finset.univ_nonempty`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.iInter_congr_Prop`, `Set.iUnion_subset`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_empty_iff_false`, `Set.mem_ofPred`, `Set.mem_range_self`, `Set.mem_singleton`, `Set.singleton_subset_iff`, `Set.subset_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (60): `AEMeasurable.add`, `AEMeasurable.comp_quasiMeasurePreserving`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `IsClosed.measurableSet`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `MeasurableSet.inter`, `MeasureTheory.AEStronglyMeasurable.comp_snd`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.comp_add_right`, `MeasureTheory.Integrable.comp_snd`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.ae_of_all`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.intervalIntegral_integral_swap`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_iSup'`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_nonneg`, `aestronglyMeasurable_indicator_iff`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_neg`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measure_Ioc_lt_top`
- Mathlib.Order (34): `Eq.trans_le`, `Filter.Eventually.of_forall`, `LE.le.eventuallyLE`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.mem_iUnion`, `Set.mem_uIcc`, `Set.right_mem_uIcc`, `Set.uIoc_subset_uIcc`, `ciSup_const`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (54): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.smul`, `Continuous.sub`, `ContinuousLinearMap.comp_id`, `ENNReal.tendsto_atTop_zero`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.isCompact_range`, `HasCompactSupport.mul_right`, `HasCompactSupport.neg`, `HasCompactSupport.smul_right`, `IsClosed.preimage`, `IsCompact.diff`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.exists_thickening_subset_open`, `IsCompact.isBounded`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `IsOpen.preimage`, `Metric.closedBall_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_thickening`, `Metric.mem_closedBall`, `Metric.mem_thickening_iff`, `Metric.self_subset_thickening`, `Metric.thickening_mono`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_comm`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isClosed_biInter`, `isClosed_closure`, `isClosed_iInter`, `isCompact_singleton`, `isOpen_Ioo`, `isOpen_iInter_of_finite`, `subset_closure`, `tsupport_comp_eq_preimage`, `tsupport_comp_subset`, `tsupport_fun_neg`, `tsupport_mul_subset_left`, `tsupport_neg`, `tsupport_smul_subset_left`

The proof also uses 577 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
