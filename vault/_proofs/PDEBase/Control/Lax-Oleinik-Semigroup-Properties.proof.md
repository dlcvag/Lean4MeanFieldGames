---
note: "Lax-Oleinik-Semigroup-Properties"
lean_digest: "sha256:0d2ecb0b3466f72a978db4941a87961b7afc4cfb9350babb875d0c57e0fd6bd1"
---

<!-- generated:start -->
# Proof of Properties of the Lax–Oleinik semigroup

The record of the Lean proof of [[Lax-Oleinik-Semigroup-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.laxOleinikSemigroup_add`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_mono`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_add_const`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_tendstoUniformly_zero`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_uniformContinuous_time`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_zero`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_isPeriodic`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_continuous`, in `PDEBase.Control.LaxOleinikSemigroup`
- `PDEBase.Control.laxOleinikSemigroup_iSup_abs_sub_le`, in `PDEBase.Control.LaxOleinikSemigroup`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Cauchy-Value-Function]]
- [[Lax-Oleinik-Semigroup]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Cauchy-Value-DPP]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (75): `Even.pow_nonneg`, `Finset.sum_const`, `Finset.sum_le_sum`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_inv`, `abs_le`, `abs_lt`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_comm`, `abs_zero`, `add_assoc`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `half_lt_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos_of_pos`, `le_abs_self`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_one_smul`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_smul`, `sq_nonneg`, `sub_add_sub_cancel`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (64): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_sq_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_eq_norm`, `dist_zero_right`, `enorm_ne_top`, `fderiv_const_apply`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `lipschitzWith_of_nnnorm_fderiv_le`, `norm_add_le`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `preimage_add_closedBall`
- Mathlib.Basic (2): `ENNReal.toReal_nonneg`, `NNReal.coe_nonneg`
- Mathlib.Data (6): `Fintype.card_fin`, `Int.cast_neg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.measure_preimage`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (45): `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `IsClosed.measurableSet`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.measurePreserving_add_left`, `MeasureTheory.measure_closedBall_lt_top`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `Real.volume_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm`, `measurableSet_Ioc`
- Mathlib.Order (31): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciSup_le`, `csInf_le`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (33): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mul_right`, `Ico_mem_nhdsGE`, `IsCompact.image`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.closure_ball_subset_closedBall`, `Metric.continuous_iff`, `Metric.isClosed_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_nhdsWithin_iff`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_pos`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isCompact_univ_pi`, `tsupport.eq_1`

The proof also uses 611 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
