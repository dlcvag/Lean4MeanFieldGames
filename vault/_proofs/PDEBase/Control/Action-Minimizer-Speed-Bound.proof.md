---
note: "Action-Minimizer-Speed-Bound"
lean_digest: "sha256:6179c964a7dbc2abcf60725696057c336daaa1188a6d9843bd2255a3cecfa349"
---

<!-- generated:start -->
# Proof of Minimizers of the action have uniformly bounded speed

The record of the Lean proof of [[Action-Minimizer-Speed-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.minimizer_speed_bound_torus`, in `PDEBase.Control.MinimizerSpeedBoundTorus`
- `PDEBase.Control.minimizer_speed_bound`, in `PDEBase.Control.MinimizerRegularity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Fixed-Endpoint-Value]]
- [[Lagrangian-Gradients]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Strong-Dual]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Periodic-Action-Minimizer-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (61): `Even.pow_nonneg`, `Finset.sum_const`, `Finset.sum_le_sum`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_pos`, `abs_sub_round`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_zero`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `inv_pos`, `inv_pos_of_pos`, `le_div_iff₀`, `map_neg`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `nsmul_eq_mul`, `one_div_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `pow_pos`, `smul_smul`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (74): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_ofNat`, `Real.rpow_two`, `Real.sq_sqrt`, `Real.sqrt_eq_rpow`, `Real.sqrt_nonneg`, `Real.sqrt_pos_of_pos`, `contDiffOn_one_iff_derivWithin`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_zero_right`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `inner_gradient_left`, `inner_sub_left`, `inner_zero_left`, `inner_zero_right`, `norm_eq_zero`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `real_inner_le_norm`, `uniqueDiffOn_Icc`
- Mathlib.Basic (9): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ExistsUnique.exists`, `ExistsUnique.unique`, `Real.holderConjugate_iff`
- Mathlib.Data (5): `Fintype.card_fin`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (45): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable_of_Icc`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.norm`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_const`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Ioc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `measurableSet_Ioc`
- Mathlib.Order (21): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `ciInf_le`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_not_ge`, `ne_of_gt`, `subset_refl`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousOn.add`, `ContinuousOn.mono`, `ContinuousOn.pow`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsMinOn.isLocalMin`, `Metric.mem_closedBall_self`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`

The proof also uses 599 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
