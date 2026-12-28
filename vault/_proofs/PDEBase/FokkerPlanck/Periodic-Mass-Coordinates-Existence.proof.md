---
note: "Periodic-Mass-Coordinates-Existence"
lean_digest: "sha256:64a192206fc0c4bd9415a9bab5d1b06e7e09bc59aebfe05cdbf3767c4b87c114"
---

<!-- generated:start -->
# Proof of Mass coordinates for a smooth continuity equation on the circle

The record of the Lean proof of [[Periodic-Mass-Coordinates-Existence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.exists_periodic_mass_coordinates`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]
- [[Mathlib-Measure-Comap]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `CharP.cast_eq_zero`, `Real.ringHom_apply`, `add_sub_cancel_right`, `add_zero`, `div_one`, `exists_nat_ge`, `map_add`, `mul_eq_zero`, `mul_inv_cancel_left₀`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (66): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.mul`, `ContDiff.prodMk`, `ContDiffAt.comp`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.contDiffWithinAt`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.hasStrictFDerivAt'`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.to_localInverse`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContDiffOn.sub`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sub`, `HasFDerivAt.prodMk`, `HasStrictFDerivAt.eventually_right_inverse`, `IsOpen.uniqueDiffOn`, `IsSymmSndFDerivAt.eq`, `contDiffAt_snd`, `contDiffOn_const`, `contDiffOn_fst`, `contDiffOn_id`, `contDiffOn_infty_iff_deriv_of_isOpen`, `contDiffOn_snd`, `contDiff_fst`, `contDiff_snd`, `deriv_const'`, `deriv_fun_add`, `deriv_id''`, `differentiableAt_const`, `differentiableAt_id`, `fderivWithin_of_isOpen`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_fst`, `is_const_of_deriv_eq_zero`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (6): `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_succ`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (16): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter`, `Function.Periodic.intervalIntegral_add_eq`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_subtype_comap`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_mul_left`, `intervalIntegral.integral_const`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_pos`, `intervalIntegral.integral_same`, `measurableSet_Icc`
- Mathlib.Order (16): `Filter.eventuallyEq_iff_exists_mem`, `Filter.mp_mem`, `Filter.tendsto_atBot_atBot`, `Filter.tendsto_atTop_atTop`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.OrdConnected.uIcc_subset`, `Set.left_mem_Icc`, `StrictMono.injective`, `StrictMono.monotone`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_of_not_ge`
- Mathlib.Topology (21): `Continuous.add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.surjective`, `ContinuousLinearMap.ext`, `ContinuousOn.comp_continuous`, `ContinuousOn.continuousWithinAt`, `ContinuousOn.mono`, `ContinuousWithinAt.continuousAt`, `IsOpen.mem_nhds`, `IsOpen.prod`, `IsPreconnected.ordConnected`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `continuous_subtype_val`, `isOpen_univ`
- TauCeti.Analysis (1): `TauCeti.contDiffOn_integral_smul_of_contDiffOn`

The proof also uses 410 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
