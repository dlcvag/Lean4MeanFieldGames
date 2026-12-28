---
note: "Differential-Game-Values-Lipschitz"
lean_digest: "sha256:d2800cdea6183ac428e8880233e6ecdba468fc9c95a7a80437b26b8c9a317ac0"
---

<!-- generated:start -->
# Proof of The values of a differential game are bounded and Lipschitz

The record of the Lean proof of [[Differential-Game-Values-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.abs_lowerGameValue_le`, in `PDEBase.Control.DifferentialGame`
- `PDEBase.Control.abs_upperGameValue_le`, in `PDEBase.Control.DifferentialGame`
- `PDEBase.Control.lowerGameValue_lipschitz`, in `PDEBase.Control.DifferentialGameDPP`
- `PDEBase.Control.upperGameValue_lipschitz`, in `PDEBase.Control.DifferentialGameDPP`

## Prerequisites

### Used in the statement

- [[Differential-Game-Data]]
- [[Differential-Game-Trajectory-Payoff]]
- [[Non-Anticipating-Strategy]]
- [[Differential-Game-Values]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Controlled-ODE-Existence-Uniqueness]]
- [[Gronwall-Integral-Form]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Real.sInf_def`, `Set.mem_neg`, `abs_add_le`, `abs_le`, `abs_neg`, `abs_of_nonneg`, `abs_sub_comm`, `add_assoc`, `add_le_add`, `add_le_add_right`, `add_sub_cancel`, `add_zero`, `div_pos`, `half_pos`, `le_of_forall_pos_le_add`, `lt_add_of_pos_right`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `pow_one`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_lt_self`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (11): `ContinuousOn.norm`, `PiLp.ext`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.norm_eq_abs`, `enorm_ne_top`, `norm_add_le`, `norm_le_zero_iff`, `norm_nonneg`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.univ_inter`
- Mathlib.MeasureTheory (43): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.ite`, `Measurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.Ico_ae_eq_Ioc`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.congr_fun_ae`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integrableOn_empty`, `MeasureTheory.setIntegral_congr_ae`, `Real.volume_Ioc`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ico`, `measurableSet_Iio`, `measurableSet_Ioc`, `measurable_const`, `measurable_id`
- Mathlib.Order (33): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.rfl`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Icc_left`, `Set.Icc_subset_Icc_right`, `Set.Ico_subset_Ico_left`, `Set.Ico_subset_Ico_right`, `Set.Ioc_eq_empty`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc_right`, `Set.mem_Ici`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `csInf_le`, `csSup_le`, `exists_lt_of_csInf_lt`, `exists_lt_of_lt_csSup`, `le_antisymm`, `le_csInf`, `le_csSup`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_of_lt_of_le`, `lt_of_not_ge`, `not_lt`
- Mathlib.Topology (17): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `continuousOn_const`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_snd`

The proof also uses 352 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
