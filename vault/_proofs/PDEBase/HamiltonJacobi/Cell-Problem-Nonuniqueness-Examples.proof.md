---
note: "Cell-Problem-Nonuniqueness-Examples"
lean_digest: "sha256:8cb82d0bbb43efa12a6294eda17564833dd6240fa3c4e7f877ca94a03f9f2ffa"
---

<!-- generated:start -->
# Proof of Explicit non-unique solutions of cell problems

The record of the Lean proof of [[Cell-Problem-Nonuniqueness-Examples]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_quadratic`, in `PDEBase.HamiltonJacobi.CorrectorExamples.OneDimLift`
- `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos`, in `PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples`
- `PDEBase.HamiltonJacobi.existsUnique_ybar_ex3`, in `PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples`
- `PDEBase.HamiltonJacobi.example_cell_nonuniqueness_cos_nonzero`, in `PDEBase.HamiltonJacobi.CorrectorExamples.NonuniquenessExamples`

## Prerequisites

### Used in the statement

- [[Corrector-Examples-Cos-Potential]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (51): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Function.Periodic.int_mul`, `Int.cast_mul`, `Int.floor_eq_iff`, `Int.fract.eq_1`, `Int.fract_add_one`, `Int.fract_eq_self`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.fract_one`, `Real.ringHom_apply`, `abs_le`, `abs_neg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_zero`, `add_neg_cancel`, `add_sub_cancel_left`, `add_zero`, `div_eq_inv_mul`, `div_lt_iff₀`, `div_one`, `ite_mul`, `lt_div_iff₀`, `map_zero`, `mul_comm`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_apply`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_div`, `zero_smul`
- Mathlib.Analysis (71): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivWithinAt.congr_of_eventuallyEq`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.union`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `InnerProductSpace.toDual_symm_apply`, `PiLp.norm_single`, `PiLp.proj_apply`, `PiLp.single_apply`, `PiLp.single_eq_same`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.cos_add_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_neg`, `Real.cos_two_pi`, `Real.cos_zero`, `Real.hasDerivAt_sin`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.sin_add_int_mul_two_pi`, `Real.sin_neg`, `Real.sin_two_pi`, `Real.sin_zero`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `convex_Icc`, `dist_zero_right`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `hasDerivWithinAt_univ`, `hasFDerivAt_const`, `inner_neg_left`, `inner_smul_right`, `inner_zero_left`, `inner_zero_right`, `norm_smul`, `strictMonoOn_of_deriv_pos`, `uniqueDiffWithinAt_Ici`, `uniqueDiffWithinAt_Iic`
- Mathlib.Data (9): `Finset.univ_unique`, `Int.cast_neg`, `Int.cast_ofNat`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_singleton_iff`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.MeasureTheory (2): `Continuous.intervalIntegrable`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`
- Mathlib.Order (27): `Eq.ge`, `Eq.le`, `Filter.Eventually.exists`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Iic_union_Ici`, `Set.mem_Iio`, `Set.mem_Ioi`, `StrictMonoOn.injOn`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (49): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.neg`, `Continuous.smul`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.comp'`, `ContinuousAt.congr`, `ContinuousAt.const_mul`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.fun_neg`, `ContinuousAt.fun_sub`, `ContinuousLinearMap.ext`, `ContinuousWithinAt.congr_of_eventuallyEq`, `Filter.Tendsto.add`, `Filter.Tendsto.sub`, `Ico_mem_nhdsGE`, `Iio_mem_nhds`, `Ioc_mem_nhdsLE`, `Ioi_mem_nhds`, `IsOpen.mem_nhds`, `Metric.continuousAt_iff`, `Real.dist_eq`, `continuousAt_const`, `continuousAt_id'`, `continuousAt_iff_continuous_left_right`, `continuous_abs`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `interior_Icc`, `intermediate_value_Ioo`, `isOpen_Ioo`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `nhdsWithin_mono`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_sub_nhds_zero_iff`

The proof also uses 533 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
