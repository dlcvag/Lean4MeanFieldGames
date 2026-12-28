---
note: "Fundamental-Lemma-Interval"
lean_digest: "sha256:43f028d7daa0f0f350d43404a47d1a44a93098003dd5987afa1db1cb2e8f2819"
---

<!-- generated:start -->
# Proof of Fundamental lemma of the calculus of variations on an interval

The record of the Lean proof of [[Fundamental-Lemma-Interval]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_mul_eq_zero`, in `AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval`
- `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_integral_smul_eq_zero`, in `AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval`
- `AnalysisBase.FunctionalAnalysis.eqOn_zero_of_ae_eq_zero_Ioo`, in `AnalysisBase.FunctionalAnalysis.FundamentalLemmaInterval`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Integral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_lt`, `sub_pos`, `zero_smul`
- Mathlib.Analysis (3): `ContinuousAt.norm`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `norm_pos_iff`
- Mathlib.Basic (1): `ENNReal.ofReal_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (10): `ContinuousOn.locallyIntegrableOn`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.ae_iff`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.measure_mono_null`, `Real.volume_Ioo`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measurableSet_Ioo`
- Mathlib.Order (16): `Filter.Tendsto.eventually`, `LT.lt.false`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_eq_empty_of_le`, `Set.Ioo_subset_Ioc_self`, `le_max_left`, `le_max_right`, `le_or_gt`, `lt_min_iff`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (8): `Continuous.continuousOn`, `ContinuousWithinAt.continuousAt`, `IsOpen.mem_nhds`, `Metric.eventually_nhds_iff`, `Real.dist_eq`, `image_eq_zero_of_notMem_tsupport`, `isOpen_Ioo`, `lt_mem_nhds`

The proof also uses 218 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
