---
note: "Periodic-Action-Equi-Absolute-Continuity"
lean_digest: "sha256:e7fb94306f8bf50f4932c10ee5071c3123ec0775b68411644efded9fa389cb43"
---

<!-- generated:start -->
# Proof of Paths with bounded action are equi-absolutely continuous

The record of the Lean proof of [[Periodic-Action-Equi-Absolute-Continuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.equiAbsolutelyContinuous_of_action_le`, in `PDEBase.Control.PeriodicActionCompactness`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Equi-Absolutely-Continuous-Paths]]
- [[Mathlib-Integral]]
- [[Periodic-Lagrangian-Action]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Periodic-Tonelli-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_sub_comm`, `add_nonneg`, `add_sub_add_left_eq_sub`, `add_zero`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos_of_pos`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `pow_pos`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (57): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow`, `Real.rpow_nonneg`, `Real.rpow_ofNat`, `Real.rpow_two`, `Real.sq_sqrt`, `Real.sqrt_eq_rpow`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_eq_norm`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `norm_neg`, `norm_nonneg`
- Mathlib.Basic (10): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.sum_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_sum`, `Real.holderConjugate_iff`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.iUnion₂_subset`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (47): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `Finset.measurableSet_biUnion`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.norm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_biUnion_finset`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.measure_biUnion_finset_le`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_const`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_nonneg`, `Real.volume_Ioc`, `Real.volume_uIoc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `measurableSet_Ioc`, `measurableSet_uIoc`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_subset_Icc`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (12): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.mono`, `IsCompact.image`, `continuousOn_const`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_nonneg`, `isCompact_univ_pi`

The proof also uses 540 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
