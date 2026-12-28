---
note: "Periodic-Action-Fixed-Endpoint-Minimizer"
lean_digest: "sha256:59f693742ccf48ffd788a90aecc54872ffc1b9344ca18e159fe57a20215f66d8"
---

<!-- generated:start -->
# Proof of Existence of a minimizer with fixed endpoints

The record of the Lean proof of [[Periodic-Action-Fixed-Endpoint-Minimizer]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_minimizer_fixedEndpoints`, in `PDEBase.Control.PeriodicActionMinimizers`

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

## Theorems used in the proof

- [[Periodic-Action-Compactness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Even.pow_nonneg`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_nonneg`, `add_zero`, `div_le_one`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `smul_smul`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (47): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.ext`, `Real.norm_eq_abs`, `Real.rpow_ofNat`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `norm_nonneg`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (5): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (4): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (21): `Continuous.comp_aestronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.integrableOn_const`, `MeasureTheory.memLp_const`, `Real.volume_Ioc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`, `measurableSet_Ioc`
- Mathlib.Order (13): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `ciInf_le`, `exists_lt_of_ciInf_lt`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (16): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousOn.add`, `ContinuousOn.mono`, `Filter.Tendsto.add`, `Filter.Tendsto.liminf_eq`, `IsCompact.image`, `TendstoUniformlyOn.tendsto_at`, `continuousOn_const`, `continuous_const`, `continuous_id`, `isCompact_univ_pi`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 540 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
