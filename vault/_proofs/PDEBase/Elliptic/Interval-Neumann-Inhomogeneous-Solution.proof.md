---
note: "Interval-Neumann-Inhomogeneous-Solution"
lean_digest: "sha256:14507146f95bd9f07e637a895ce7e8ec68e84a5370d2df08573260516352c23b"
---

<!-- generated:start -->
# Proof of Inhomogeneous Neumann problem on an interval

The record of the Lean proof of [[Interval-Neumann-Inhomogeneous-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interval_neumann_inhomogeneous_solution`, in `PDEBase.Elliptic.IntervalSturmLiouville`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

- [[Interval-Sobolev-Product-Rule]]
- [[Interval-Neumann-Homogeneous-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Even.pow_nonneg`, `add_nonneg`, `add_sub_cancel`, `add_zero`, `even_two_mul`, `mul_one`, `neg_eq_zero`, `one_le_two`, `sq`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (16): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.mul`, `ContDiff.pow`, `HasDerivAt.add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `IsCompact.exists_bound_of_continuousOn`, `contDiff_const`, `contDiff_id`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (28): `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul`, `ContDiffOn.absolutelyContinuousOnInterval`, `ContinuousOn.aestronglyMeasurable`, `IntervalIntegrable.add`, `IntervalIntegrable.const_mul`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.neg`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.memLp_const`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_sub`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (10): `Filter.EventuallyEq.rfl`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (4): `Continuous.continuousOn`, `ContinuousOn.add`, `ContinuousOn.sub`, `image_eq_zero_of_notMem_tsupport`

The proof also uses 302 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
