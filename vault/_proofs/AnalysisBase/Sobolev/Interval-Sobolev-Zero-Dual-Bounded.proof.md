---
note: "Interval-Sobolev-Zero-Dual-Bounded"
lean_digest: "sha256:a2fbf7743235fae7e2ea352356d1bc690c008682ac1b755a8af9816e5a482be0"
---

<!-- generated:start -->
# Proof of Gradient-only dual representation of $W_0^{1,p}(a, b)$ on a bounded interval

The record of the Lean proof of [[Interval-Sobolev-Zero-Dual-Bounded]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.intervalSobolevZero_strongDual_representation_bounded`, in `AnalysisBase.Sobolev.IntervalDual`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Interval-Sobolev-Spaces]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Function.support_mul_subset_right`, `LinearEquiv.apply_symm_apply`, `LinearEquiv.symm_apply_apply`, `abs_neg`, `abs_of_nonneg`, `add_le_add`, `add_mul`, `add_sub_cancel`, `div_le_one_of_le₀`, `div_one`, `div_pos`, `div_zero`, `inv_nonneg`, `le_add_of_nonneg_left`, `map_sub`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_sub`, `one_div`, `one_div_nonneg`, `one_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (34): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ENNReal.ofReal_rpow_of_nonneg`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_nonneg`, `Real.rpow_one`, `WithLp.prod_norm_eq_of_L1`, `contDiffOn_const`, `contDiff_const`, `contDiff_one_iff_deriv`, `enorm_ne_top`, `exists_extension_norm_eq`, `norm_le_zero_iff`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (12): `ENNReal.HolderConjugate.one_le`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_add`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.MeasureTheory (60): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (29): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.Ioo_subset_Ioo`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (22): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousOn.mono`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isOpen_Ioo`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 426 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
