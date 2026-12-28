---
note: "Sobolev-Restricted-To-Lines"
lean_digest: "sha256:36da11ffbf34b74566f8ee8c350767f29eee33df1b2a2366392ffa35fe83b058"
---

<!-- generated:start -->
# Proof of Sobolev functions restricted to coordinate lines

The record of the Lean proof of [[Sobolev-Restricted-To-Lines]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.sobolev_restricted_to_lines`, in `AnalysisBase.Sobolev.SobolevLines`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_empty`, `abs_le`, `abs_lt`, `add_assoc`, `add_right_injective`, `add_smul`, `add_sub_cancel_left`, `add_zero`, `exists_nat_ge`, `exists_nat_gt`, `left_ne_zero_of_mul`, `lt_add_one`, `mul_comm`, `mul_one`, `neg_eq_zero`, `neg_mul`, `one_ne_zero`, `one_smul`, `right_ne_zero_of_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (47): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.deriv`, `HasCompactSupport.exists_bound_of_continuous`, `HasCompactSupport.fderiv`, `HasDerivAt.comp`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `PiLp.norm_single`, `Real.norm_eq_abs`, `contDiff_apply`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_infty_iff_deriv`, `contDiff_pi`, `contDiff_snd`, `dist_zero_right`, `hasDerivAt_id`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `tsupport_deriv_subset`
- Mathlib.Data (11): `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Function.Injective.preimage_image`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_eq_self_of_subset_left`, `Set.mem_image_of_mem`, `Set.prod_mono`, `Set.univ_inter`, `Set.univ_prod_univ`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (114): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `AbsolutelyContinuousOnInterval.mono`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LocallyIntegrable.ae_hasDerivAt_integral`, `Measurable.comp`, `MeasurableEquiv.apply_symm_apply`, `MeasurableEquiv.injective`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.piFinSuccAbove_symm_apply`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.inter`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.comp_quasiMeasurePreserving`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.neg`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.comp_snd`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrable.integrable_smul_right_of_hasCompactSupport`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.LocallyIntegrable.sub`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.quasiMeasurePreserving_fst`, `MeasureTheory.Measure.quasiMeasurePreserving_snd`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MeasurePreserving.integrableOn_comp_preimage`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.QuasiMeasurePreserving.comp`, `MeasureTheory.QuasiMeasurePreserving.prodMap`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_add_left_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.locallyIntegrable_iff`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measurePreserving_piFinSuccAbove`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_univ`, `MeasureTheory.sub_ae_eq_zero`, `PiLp.volume_preserving_toLp`, `generateFrom_prod`, `intervalIntegrable_iff`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `isPiSystem_prod`, `measurableSet_Icc`, `measurableSet_Ioc`, `measurableSet_Ioo`, `measurableSet_ball`, `measurableSet_closedBall`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_snd`, `measure_Ioo_lt_top`
- Mathlib.Order (34): `Filter.Eventually.exists`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.rfl`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.not_ge`, `LT.lt.trans`, `Set.Icc_subset_Icc`, `Set.Ioc_eq_empty`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.mem_Icc`, `Set.mem_Ioc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `Set.uIoc_subset_uIcc`, `le_max_left`, `le_max_right`, `le_of_not_ge`, `le_of_not_gt`, `le_or_gt`, `le_rfl`, `le_trans`, `lt_of_le_of_lt`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (32): `Bornology.IsBounded.subset_ball_lt`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.mul`, `ContinuousLinearMap.map_zero`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.comp_left`, `HasCompactSupport.isCompact`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `Homeomorph.continuous`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `LipschitzWith.const`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `isCompact_uIcc`, `isOpen_Ioo`, `subset_tsupport`, `tsum_zero`

The proof also uses 483 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
