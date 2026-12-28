---
note: "Time-Dependent-First-Order-Energy-Bound"
lean_digest: "sha256:018f20d5740b2ee249cc6d2aca9c38a73f3b75cd749c900bb186c0f9e60e065e"
---

<!-- generated:start -->
# Proof of First-order energy estimate for a time-dependent mean-field game

The record of the Lean proof of [[Time-Dependent-First-Order-Energy-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.TimeDependentExistence.timeDependent_first_order_energy_bound`, in `MFG.TimeDependentExistence.FirstOrderEnergy`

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

- Mathlib.Algebra (68): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_div`, `Finset.sum_le_sum`, `Finset.sum_neg_distrib`, `Finset.sum_sub_distrib`, `Function.Periodic.int_mul`, `Int.floor_le`, `Int.lt_floor_add_one`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_apply`, `add_nonneg`, `add_zero`, `div_div_eq_mul_div`, `div_le_div_of_nonneg_left`, `div_le_one`, `div_nonneg`, `div_nonpos_of_nonpos_of_nonneg`, `div_one`, `div_pos`, `inv_one`, `le_abs_self`, `le_div_iff₀`, `mul_add`, `mul_assoc`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_of_nonpos_right`, `mul_le_of_le_one_left`, `mul_le_of_le_one_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_nonneg`, `one_div`, `one_le_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_apply`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_le_iff_le_add'`, `sub_nonneg`, `sub_self`, `sub_sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (50): `AddCircle.integral_haarAddCircle`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.prodMk`, `ContDiff.sub`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.mul`, `HasDerivAt.prodMk`, `HasDerivAt.sub_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `Real.contDiff_cos`, `Real.cos_add_two_pi`, `Real.cos_two_pi_sub`, `Real.pi_pos`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `Real.strictAntiOn_cos`, `UnitAddTorus.integral_preimage`, `contDiff_apply`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `fderiv_fun_sub`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Data (15): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (55): `AddCircle.integral_liftIoc_eq_intervalIntegral`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `Measurable.aemeasurable`, `MeasurableEmbedding.id`, `MeasurableEmbedding.prodMap`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_eval`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_toLp`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Ioc`, `measurable_pi_apply`
- Mathlib.Order (28): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.mem_Ioc`, `Set.uIcc_of_le`, `StrictAntiOn.antitoneOn`, `le_csSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (35): `AddCircle.liftIoc_coe_apply`, `AddCircle.liftIoc_zero_continuous`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.div`, `Continuous.div_const`, `Continuous.finInsertNth`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.neg`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp_continuous`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `continuousOn_const`, `continuousOn_id`, `continuous_abs`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isCompact_univ_pi`

The proof also uses 600 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
