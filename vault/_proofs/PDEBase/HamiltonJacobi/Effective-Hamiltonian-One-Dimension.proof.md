---
note: "Effective-Hamiltonian-One-Dimension"
lean_digest: "sha256:79f4c62e8000217660c4b029fc2e6c79a1e55cc012ae3964ecb48fa76839bda1"
---

<!-- generated:start -->
# Proof of Effective Hamiltonians of |p|^2 - V and |p| - V in dimension one

The record of the Lean proof of [[Effective-Hamiltonian-One-Dimension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_quadratic`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.isPeriodicCoerciveHamiltonian_norm`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.existsUnique_lambda_sqrt`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_le_mean`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic_of_integral_eq`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_quadratic`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_norm`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneDim`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[One-Dimensional-Potential-Hamiltonians]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Characterization]]
- [[Norm-Potential-Corrector-Uniqueness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (56): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_singleton`, `Function.Periodic.exists_mem_Ico₀`, `Function.Periodic.int_mul`, `Function.Periodic.sub_int_mul_eq`, `Int.floor_add_one`, `Int.floor_eq_iff`, `Int.floor_le`, `Int.lt_floor_add_one`, `Real.ringHom_apply`, `abs_eq`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_one`, `abs_zero`, `add_neg_cancel`, `add_neg_cancel_left`, `add_sub_cancel_left`, `add_zero`, `div_eq_inv_mul`, `div_lt_iff₀`, `div_one`, `ite_mul`, `lt_div_iff₀`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_add_cancel`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (40): `ContDiff.continuous`, `EuclideanSpace.norm_eq`, `HasDerivAt.add_const`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivWithinAt.comp`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_of_eventuallyEq`, `HasDerivWithinAt.continuousWithinAt`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.sub`, `HasDerivWithinAt.sub_const`, `PiLp.norm_single`, `PiLp.single_apply`, `PiLp.single_eq_same`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_zero`, `continuous_norm`, `hasDerivAt_id`, `hasDerivWithinAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `inner_neg_left`, `inner_smul_right`, `monotone_of_deriv_nonneg`, `norm_smul`
- Mathlib.Data (8): `Finset.univ_unique`, `Int.cast_add`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_singleton_iff`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.MeasureTheory (16): `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegrable_const`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_same`
- Mathlib.Order (32): `Eq.ge`, `Eq.le`, `Filter.Eventually.exists`, `Filter.EventuallyEq.filter_mono`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.lt_or_eq`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Icc_self`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_Iio`, `Set.mem_Ioi`, `StrictMonoOn.injOn`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `not_le`
- Mathlib.Topology (34): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.neg`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.sub`, `Ico_mem_nhdsGE`, `Iio_mem_nhds`, `Ioc_mem_nhdsLE`, `Ioi_mem_nhds`, `Ioo_mem_nhds`, `IsCompact.bddAbove_image`, `IsOpen.mem_nhds`, `continuousAt_iff_continuous_left_right`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_pow`, `continuous_snd`, `intermediate_value_Icc`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_sub_nhds_zero_iff`

The proof also uses 448 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
