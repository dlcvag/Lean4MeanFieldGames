---
note: "Time-Dependent-Second-Order-Energy-Bound"
lean_digest: "sha256:4848a4463f6d70c173df12e407e97cbd1562825fa9f12eee760f8a9bf1328f9a"
---

<!-- generated:start -->
# Proof of Second-order energy estimate for a time-dependent mean-field game

The record of the Lean proof of [[Time-Dependent-Second-Order-Energy-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.TimeDependentExistence.timeDependent_second_order_energy_bound`, in `MFG.TimeDependentExistence.SecondOrderEnergy`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_apply`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_zero`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `FunLike.coe_sum`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_lt`, `abs_mul`, `abs_nonneg`, `add_apply`, `add_zero`, `le_abs_self`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_le_abs`, `one_apply_eq_self`, `one_div`, `smul_apply`, `sq`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (58): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.pow`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.comp_contDiff`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `Differentiable.continuous`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableOn.differentiableAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.mul`, `HasDerivAt.prodMk`, `HasDerivAt.sum`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.sum`, `Real.norm_eq_abs`, `contDiffOn_infty_iff_deriv_of_isOpen`, `contDiff_const`, `contDiff_id`, `contDiff_infty_iff_fderiv`, `contDiff_pi`, `contDiff_snd`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_pi`, `hasFDerivAt_const`, `hasFDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (16): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (38): `Continuous.aestronglyMeasurable`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `Real.volume_real_Ioc`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`, `measurableSet_Ioc`
- Mathlib.Order (15): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc_right`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `Set.uIcc_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_of_lt_of_le`, `max_eq_left`
- Mathlib.Topology (22): `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.mul`, `Continuous.neg`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_Ioi`

The proof also uses 448 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
