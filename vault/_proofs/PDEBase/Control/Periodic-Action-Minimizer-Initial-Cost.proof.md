---
note: "Periodic-Action-Minimizer-Initial-Cost"
lean_digest: "sha256:ebbe6c30b60dd176865ccd2b681d9fc2caa5ba259469094a7854fa891345bc27"
---

<!-- generated:start -->
# Proof of Existence of a minimizer of the action with an initial cost

The record of the Lean proof of [[Periodic-Action-Minimizer-Initial-Cost]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_minimizer_initialCost`, in `PDEBase.Control.PeriodicActionMinimizers`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Periodic-Lagrangian-Action]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Fixed-Endpoint-Value]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

## Theorems used in the proof

- [[Periodic-Action-Fixed-Endpoint-Minimizer]]
- [[Fixed-Endpoint-Value-Lower-Semicontinuous]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (48): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_pos`, `add_nonneg`, `add_pos'`, `add_sub_add_left_eq_sub`, `add_zero`, `div_le_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos_of_pos`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `smul_smul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (57): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_ofNat`, `Real.rpow_two`, `Real.sq_sqrt`, `Real.sqrt_eq_rpow`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_eq_norm`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Basic (8): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `NNReal.coe_nonneg`, `Real.holderConjugate_iff`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (42): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.norm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_const`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Ioc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `measurableSet_Ioc`
- Mathlib.Order (20): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `ciInf_le`, `le_ciInf`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `subset_refl`
- Mathlib.Topology (19): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.lowerSemicontinuous`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.mono`, `IsCompact.image`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LowerSemicontinuous.add`, `LowerSemicontinuous.lowerSemicontinuousOn`, `LowerSemicontinuousOn.exists_isMinOn`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 556 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
