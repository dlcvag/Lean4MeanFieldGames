---
note: "Interval-Sobolev-Cutoff-Product"
lean_digest: "sha256:4efe5cb5bf64a63170e0e570f18b09721424f8c9056d2ecfebccbfd20de6c917"
---

<!-- generated:start -->
# Proof of Product Rule with a C¹ Function in W^{1,p}(a, b)

The record of the Lean proof of [[Interval-Sobolev-Cutoff-Product]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_sobolev_cutoff_product`, in `AnalysisBase.Sobolev.IntervalExtension`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `neg_eq_zero`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (9): `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.mul`, `IsCompact.exists_bound_of_continuousOn`, `deriv_mul`, `enorm_ne_top`, `norm_mul`, `norm_nonneg`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (17): `ContinuousOn.aestronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.ae_restrict_mem`, `Real.volume_Ioo`, `intervalIntegrable_iff_integrableOn_Ioo_of_le`, `intervalIntegral.integral_add`, `measurableSet_Icc`, `measurableSet_Ioo`
- Mathlib.Order (6): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Icc_self`, `le_rfl`
- Mathlib.Topology (4): `Continuous.continuousOn`, `Continuous.mul`, `HasCompactSupport.mul_left`, `tsupport_mul_subset_right`

The proof also uses 179 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
