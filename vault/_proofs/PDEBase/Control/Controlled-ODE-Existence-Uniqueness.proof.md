---
note: "Controlled-ODE-Existence-Uniqueness"
lean_digest: "sha256:ce37712d5d220a186a3e1c159777e3772e70d5db0f5bf1d0eb641cf116637235"
---

<!-- generated:start -->
# Proof of Existence and uniqueness for a controlled ODE with a measurable control

The record of the Lean proof of [[Controlled-ODE-Existence-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.controlledODE_exists`, in `PDEBase.Control.ControlledODEExistence`
- `PDEBase.Control.controlledODE_exists_unique_lipschitz`, in `PDEBase.Control.ControlledODEExistence`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

- [[Controlled-ODE-Trajectory-Estimates]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `Finset.sum_range_sub`, `Right.add_pos_of_nonneg_of_pos`, `abs_nonneg`, `abs_of_nonneg`, `add_sub_add_left_eq_sub`, `add_sub_cancel_left`, `add_zero`, `div_one`, `eq_sub_of_add_eq'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_pow`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_one`, `sub_eq_zero`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (8): `Filter.Tendsto.norm`, `Real.summable_pow_div_factorial`, `Summable.of_norm_bounded`, `dist_eq_norm`, `integral_pow`, `norm_le_zero_iff`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (9): `Nat.cast_add`, `Nat.cast_mul`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Nat.factorial_pos`, `Nat.factorial_succ`, `Set.univ_inter`
- Mathlib.Logic (2): `Equiv.injective`, `Function.iterate_succ_apply'`
- Mathlib.MeasureTheory (28): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mono_set`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.integrableOn_empty`, `Real.volume_Ioc`, `intervalIntegrable_const`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`, `measurableSet_Ioc`
- Mathlib.Order (14): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.tendsto_add_atTop_nat`, `LE.le.trans`, `LT.lt.le`, `Set.Ioc_eq_empty`, `Set.uIoc_of_le`, `le_of_lt`, `le_refl`, `le_rfl`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (22): `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.div_const`, `Continuous.fun_pow`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousOn.mono`, `Filter.Tendsto.add`, `Filter.Tendsto.sub`, `HasSum.tendsto_sum_nat`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.of_dist_le_mul`, `Summable.hasSum`, `continuousOn_const`, `continuous_const`, `continuous_id`, `continuous_id'`, `le_of_tendsto'`, `summable_nat_add_iff`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 325 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
