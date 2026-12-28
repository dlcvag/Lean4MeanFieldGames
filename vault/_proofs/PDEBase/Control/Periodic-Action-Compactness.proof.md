---
note: "Periodic-Action-Compactness"
lean_digest: "sha256:1eb8e241aa723140c9b8678d5120de27b0d17c7a2a0f141f54d55b5128af6841"
---

<!-- generated:start -->
# Proof of Compactness and lower semicontinuity of the action

The record of the Lean proof of [[Periodic-Action-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_subseq_lsc`, in `PDEBase.Control.PeriodicActionCompactness`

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
- [[Equi-Absolutely-Continuous-Paths]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lp]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Weak-Sequential-Compactness]]
- [[Periodic-Action-Equi-Absolute-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (57): `Even.pow_nonneg`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_insert`, `Finset.sum_ite_eq`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.add_apply`, `Pi.single_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_nonneg`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel`, `add_zero`, `div_one`, `div_pos`, `even_two_mul`, `inv_pos`, `inv_pos_of_pos`, `map_neg`, `map_sum`, `map_zero`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `pow_pos`, `smul_eq_mul`, `sq_nonneg`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (77): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.smul`, `Continuous.clm_comp`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.lipschitzWith`, `ContinuousLinearMap.opNorm_le_bound`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.Tendsto.rpow_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow`, `Real.rpow_nonneg`, `Real.rpow_ofNat`, `Real.rpow_two`, `Real.sqrt_eq_rpow`, `Real.sqrt_sq`, `Real.zero_rpow`, `WithLp.ofLp_sum`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_univ`, `deriv.fun_neg`, `differentiable_id`, `dist_eq_norm`, `enorm_ne_top`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_prodMk_right`, `innerSL_apply_apply`, `inner_sub_left`, `inner_sub_right`, `isBounded_iff_forall_norm_le`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_zero`, `real_inner_comm`, `squeeze_zero_norm`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (13): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.one_lt_ofReal`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.ennrealOfReal`, `Real.holderConjugate_iff`
- Mathlib.Data (9): `Finset.induction_on`, `Finset.mem_insert`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_eq_left`, `Set.mem_iUnion₂`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (65): `Continuous.comp_aestronglyMeasurable`, `ContinuousLinearMap.coeFn_compLpL`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.sub`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.sub`, `MeasureTheory.L2.integrable_inner`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.integrable_norm_rpow`, `MeasureTheory.MemLp.mono`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.sub`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isSeparable_of_sigmaFinite`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_const`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_Ioc`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `measurableSet_Ioc`
- Mathlib.Order (30): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.filter_mono`, `Filter.EventuallyEq.symm`, `Filter.IsBoundedUnder.isCoboundedUnder_flip`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.eventually_all_finite`, `Filter.isBoundedUnder_of`, `Filter.liminf_le_liminf`, `Filter.mp_mem`, `Filter.strictMono_subseq_of_tendsto_atTop`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc_right`, `Set.uIcc_of_le`, `StrictMono.comp`, `StrictMono.tendsto_atTop`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`, `ne_of_gt`, `not_le`, `strictMono_id`
- Mathlib.Topology (33): `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousOn.add`, `ContinuousOn.mono`, `Filter.Tendsto.add`, `Filter.Tendsto.const_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.dist`, `Filter.Tendsto.isBoundedUnder_ge`, `Filter.Tendsto.liminf_eq`, `Filter.Tendsto.neg`, `Filter.Tendsto.pow`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub_const`, `IsCompact.image`, `LipschitzWith.isBounded_image`, `Metric.tendstoUniformlyOn_iff`, `Metric.tendsto_nhds`, `continuousOn_const`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_triangle4`, `exists_seq_tendsto_liminf`, `finite_cover_balls_of_compact`, `isCompact_univ_pi`, `le_of_tendsto'`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_pi_nhds`

The proof also uses 653 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
