---
note: "Weak-Time-Derivative-Primitive"
lean_digest: "sha256:a22b36d52ee9c6259dbd9870501130a3b0ba68a56b105795419ef44cc8bd883e"
---

<!-- generated:start -->
# Proof of A function with a weak time derivative and an initial value is its primitive

The record of the Lean proof of [[Weak-Time-Derivative-Primitive]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.ae_eq_primitive_of_weak`, in `AnalysisBase.Sobolev.WeakTimeDerivativePrimitive`
- `AnalysisBase.Sobolev.nonneg_of_ae_nonneg_of_continuousOn`, in `AnalysisBase.Sobolev.WeakTimeDerivativePrimitive`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Set.indicator.eq_1`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_lt`, `mul_comm`, `mul_sub`, `neg_eq_zero`, `neg_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (5): `ContDiff.continuous`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiff_one_iff_deriv`
- Mathlib.Data (2): `Nat.cast_zero`, `Set.inter_comm`
- Mathlib.MeasureTheory (46): `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.stronglyMeasurable`, `MeasurableSet.inter`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.intervalIntegrable`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.IntegrableOn.mul_continuousOn_of_subset`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.LocallyIntegrable.sub`, `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.StronglyMeasurable.stronglyMeasurableAtFilter`, `MeasureTheory.ae_iff`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_mono_null`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`, `Real.volume_Ioo`, `intervalIntegral.continuous_primitive`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_symm`, `measurableSet_Ici`, `measurableSet_Ioc`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (18): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.mem_Ici`, `Set.mem_Ioc`, `le_max_left`, `le_max_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `max_lt`, `min_le_left`, `min_le_right`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `HasCompactSupport.mul_right`, `Metric.continuousWithinAt_iff`, `Real.dist_eq`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `isOpen_Ioo`

The proof also uses 253 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
