---
note: "Heat-Cauchy-Initial-Value-Problem"
lean_digest: "sha256:e91cdfc97ed1ccea74813c0e7225cba6e163472cf8961e9cc9b178bb8dc9bf74"
---

<!-- generated:start -->
# Proof of Solution of the homogeneous Cauchy problem for the heat equation

The record of the Lean proof of [[Heat-Cauchy-Initial-Value-Problem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Parabolic.heatCauchy_integrable`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatCauchy_contDiffOn`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatCauchy_heat_eq`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatCauchy_tendsto`, in `PDEBase.Parabolic.HeatCauchy`
- `PDEBase.Parabolic.heatCauchy_initial_value_problem`, in `PDEBase.Parabolic.HeatCauchy`

## Prerequisites

### Used in the statement

- [[Heat-Kernel]]
- [[Mathlib-Integral]]
- [[Heat-Cauchy-Convolution]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Heat-Kernel-Smoothness-And-PDE]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (70): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.prod_const`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos_of_pos`, `abs_sub`, `add_comm`, `add_halves`, `add_lt_add`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `le_abs_self`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_self_pow₀`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `mul_sub`, `neg_div`, `neg_le_neg`, `neg_mul`, `neg_neg_of_pos`, `neg_zero`, `one_le_pow₀`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `pow_le_pow_right₀`, `pow_mul`, `pow_nonneg`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sq_nonneg`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `two_pos`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (96): `ContDiff.comp_contDiffOn`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiffAt.contDiffWithinAt`, `ContDiffAt.inv`, `ContDiffAt.mul`, `ContDiffAt.neg`, `ContDiffAt.rpow_const_of_ne`, `ContDiffOn.clm_apply`, `ContDiffOn.comp_contDiff`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_iteratedFDerivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderiv_of_isOpen`, `ContDiffOn.mul`, `Continuous.norm`, `Continuous.rexp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.hasTemperateGrowth`, `ContinuousLinearMap.iteratedFDerivWithin_comp_right`, `ContinuousMultilinearMap.norm_compContinuousLinearMap_le`, `ContinuousOn.norm`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableOn.differentiableAt`, `Filter.EventuallyEq.fderiv_eq`, `Function.HasTemperateGrowth.comp`, `Function.HasTemperateGrowth.norm_iteratedFDeriv_le_uniform`, `Function.hasTemperateGrowth_norm_sq`, `GaussianFourier.integral_rexp_neg_mul_sq_norm`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_smul`, `HasFDerivAt.continuousAt`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub_const`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.uniqueDiffOn`, `Real.contDiff_exp`, `Real.exp_add`, `Real.exp_le_exp`, `Real.exp_pos`, `Real.iter_deriv_exp`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.pow_div_factorial_le_exp`, `Real.rpow_add`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.tendsto_exp_atBot`, `contDiffAt_const`, `contDiffAt_id`, `contDiffAt_snd`, `contDiffOn_const`, `contDiffOn_infty`, `contDiffOn_succ_iff_fderiv_of_isOpen`, `contDiffOn_zero`, `contDiff_const`, `contDiff_id`, `dist_eq_norm`, `finrank_euclideanSpace`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_integral_of_dominated_of_fderiv_le`, `hasFDerivAt_snd`, `iteratedDeriv_eq_iterate`, `iteratedFDerivWithin_of_isOpen`, `iteratedFDerivWithin_univ`, `norm_iteratedFDerivWithin_comp_le`, `norm_iteratedFDerivWithin_mul_le`, `norm_iteratedFDeriv_clm_apply_const`, `norm_iteratedFDeriv_eq_norm_iteratedDeriv`, `norm_iteratedFDeriv_fderiv`, `norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_zero`, `norm_nonneg`, `norm_prod_le_iff`, `norm_smul`, `norm_sub_le`, `norm_zero`, `toReal_enorm`, `uniqueDiffOn_univ`
- Mathlib.Basic (3): `DFunLike.congr_fun`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`
- Mathlib.Data (13): `Finset.mem_range_succ_iff`, `Fintype.card_fin`, `Nat.cast_add`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_pos`, `Nat.cast_pos'`, `Nat.cast_zero`, `Nat.factorial_le`, `Nat.factorial_pos`, `Nat.sum_range_choose`, `Set.mapsTo_univ`
- Mathlib.MeasureTheory (28): `Continuous.aestronglyMeasurable`, `ContinuousLinearMap.integral_apply`, `IsOpen.measure_pos`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.comp_sub_left`, `MeasureTheory.Integrable.comp_sub_right`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_undef`, `MeasureTheory.integral_zero`, `MeasureTheory.norm_integral_le_integral_norm`
- Mathlib.Order (30): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.tendsto_neg_atTop_atBot`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.EqOn.eventuallyEq_of_mem`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt_of_ge`
- Mathlib.Topology (37): `Continuous.comp'`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.fst_prod_snd`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.mono`, `Filter.Tendsto.const_mul`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.continuousAt_iff`, `Metric.mem_ball`, `Metric.tendsto_nhdsWithin_nhds`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_mul`, `continuous_snd`, `isOpen_Ioi`, `isOpen_lt`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_inv_nhdsGT_zero`, `tendsto_nhdsWithin_iff`

The proof also uses 601 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
