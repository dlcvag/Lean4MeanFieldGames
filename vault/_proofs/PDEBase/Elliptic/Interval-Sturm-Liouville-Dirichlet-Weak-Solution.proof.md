---
note: "Interval-Sturm-Liouville-Dirichlet-Weak-Solution"
lean_digest: "sha256:ca19a2063e6db578441c3f546117a50679713a41c0d654e3258105edfdbddcb8"
---

<!-- generated:start -->
# Proof of Weak solution of the Sturm–Liouville Dirichlet problem on an interval

The record of the Lean proof of [[Interval-Sturm-Liouville-Dirichlet-Weak-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_sturm_liouville_dirichlet_weak_solution`, in `PDEBase.Elliptic.IntervalSturmLiouville`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Function.support_mul_subset_right`, `LinearMap.mem_ker`, `Pi.add_apply`, `Pi.smul_apply`, `Real.ringHom_apply`, `Submodule.coe_iInf`, `Submodule.mem_iInf`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_nonneg`, `add_zero`, `conj_trivial`, `div_pos`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `one_le_two`, `one_mul`, `smul_eq_mul`, `sq`, `sq_abs`, `sq_eq_zero_iff`, `sq_le_sq`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (32): `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.support_normed_eq`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `InnerProductSpace.toDual_symm_apply`, `IsCoercive.continuousLinearEquivOfBilin_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LinearMap.mkContinuous_apply`, `Real.norm_eq_abs`, `WithLp.prod_inner_apply`, `contDiffOn_const`, `contDiff_const`, `contDiff_id`, `contDiff_one_iff_deriv`, `deriv_const'`, `deriv_id''`, `enorm_ne_top`, `inner_zero_left`, `norm_mul`, `norm_nonneg`, `real_inner_comm`, `real_inner_self_eq_norm_mul_norm`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.empty_subset`, `Set.eq_empty_or_nonempty`, `Set.ext`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.MeasureTheory (73): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.continuousOn`, `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.L2.inner_def`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.ext_iff`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul`, `MeasureTheory.Measure.eqOn_Ioo_of_ae_eq`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.locallyIntegrableOn_const`, `MeasureTheory.memLp_const`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.setIntegral_congr_ae`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Ioo`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (33): `Eq.subset`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.rfl`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioc_self`, `Set.left_mem_Icc`, `Set.left_mem_uIcc`, `Set.mem_Icc`, `Set.mem_Ioo`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (26): `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearMap.isClosed_ker`, `ContinuousOn.mono`, `ContinuousOn.sub`, `HasCompactSupport.mul_left`, `HasCompactSupport.of_support_subset_isCompact`, `HasCompactSupport.sub`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `Metric.ball_subset_closedBall`, `Metric.isClosed_closedBall`, `Real.closedBall_eq_Icc`, `Set.EqOn.of_subset_closure`, `closure_Ioo`, `closure_minimal`, `continuous_id`, `image_eq_zero_of_notMem_tsupport`, `isClosed_Icc`, `isClosed_iInter`, `isOpen_Ioo`, `subset_tsupport`, `tsupport_smul_subset_right`, `tsupport_sub`

The proof also uses 482 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
