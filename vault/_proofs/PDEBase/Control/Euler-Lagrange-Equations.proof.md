---
note: "Euler-Lagrange-Equations"
lean_digest: "sha256:98b377745fd92005af8675087ab987d75d7f389981109e12de8a256551eceb92"
---

<!-- generated:start -->
# Proof of Euler–Lagrange equations

The record of the Lean proof of [[Euler-Lagrange-Equations]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.euler_lagrange_equations`, in `PDEBase.Control.EulerLagrange`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Fundamental-Lemma-Interval]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `RingHom.id_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_comm`, `add_zero`, `map_add`, `mul_comm`, `one_smul`, `smul_add`, `smul_neg`, `smul_zero`, `sub_eq_neg_add`, `sub_neg_eq_add`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (57): `ContDiff.comp`, `ContDiff.comp_contDiffOn`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiffAt.differentiableAt`, `ContDiffOn.add`, `ContDiffOn.const_smul`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.opNorm_comp_le`, `ContinuousOn.clm_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivWithinAt.add`, `HasDerivWithinAt.const_smul`, `HasDerivWithinAt.derivWithin`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.hasDerivAt_eq_zero`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LinearIsometryEquiv.norm_map`, `contDiff_const`, `derivWithin_of_mem_nhds`, `gradient.congr_simp`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_add_right`, `inner_gradient_left`, `inner_self_eq_zero`, `inner_smul_right`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `real_inner_comm`, `uniqueDiffOn_Icc`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (14): `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `ContinuousOn.locallyIntegrableOn`, `MeasureTheory.integral_indicator`, `intervalIntegrable_const`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivAt`, `intervalIntegral.integral_sub`, `measurableSet_Ioc`, `measurableSet_Ioo`, `measurableSet_uIoc`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.mem_Ioo`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `le_rfl`, `max_eq_right`, `min_eq_left`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.map_add`, `ContinuousLinearMap.smul_comp`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.prodMk`, `ContinuousOn.smul`, `Icc_mem_nhds`, `IsCompact.prod`, `IsOpen.mem_nhds`, `continuousOn_const`, `continuousOn_fst`, `continuousOn_id`, `continuousOn_snd`, `continuous_snd`, `image_eq_zero_of_notMem_tsupport`, `isOpen_Ioo`

The proof also uses 275 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
