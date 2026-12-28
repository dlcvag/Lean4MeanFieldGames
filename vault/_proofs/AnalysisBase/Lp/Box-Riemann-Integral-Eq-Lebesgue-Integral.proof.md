---
note: "Box-Riemann-Integral-Eq-Lebesgue-Integral"
lean_digest: "sha256:7be9617989f1a968b7ad942878ff288f1dc6ec9fddbaf0c64550d9ec1b5a7f90"
---

<!-- generated:start -->
# Proof of Consistency of the Riemann and Lebesgue integrals on a box

The record of the Lean proof of [[Box-Riemann-Integral-Eq-Lebesgue-Integral]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integrableOn_and_boxIntegral_eq_of_riemannIntegrable`, in `AnalysisBase.Lp.RiemannLebesgue`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]

## Theorems used in the proof

- [[Box-Riemann-Integrable-Bounded-And-Continuous-AE]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `mul_one`
- Mathlib.Analysis (13): `BoxIntegral.Box.Ioo_ae_eq_Icc`, `BoxIntegral.Box.Ioo_subset_Icc`, `BoxIntegral.Box.coe_ae_eq_Icc`, `BoxIntegral.Box.isCompact_Icc`, `BoxIntegral.Box.measurableSet_Icc`, `BoxIntegral.Box.measure_Icc_lt_top`, `BoxIntegral.Box.volume_apply'`, `BoxIntegral.BoxAdditiveMap.volume_apply`, `BoxIntegral.HasIntegral.integral_eq`, `BoxIntegral.hasIntegral_congr`, `MeasureTheory.AEContinuous.hasBoxIntegral`, `MeasureTheory.Measure.toBoxAdditive_apply`, `isBounded_iff_forall_norm_le`
- Mathlib.Data (7): `Set.EqOn.symm`, `Set.ext`, `Set.finite_univ`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_image_of_mem`, `Set.sdiff_eq`
- Mathlib.MeasureTheory (19): `ContinuousOn.aestronglyMeasurable`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.restrict`, `MeasureTheory.HasFiniteIntegral.of_bounded`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.Measure.le_iff`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply'`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.ae_eq_set`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_eq_measure_of_null_sdiff`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_union_null`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_congr_set`, `measurableSet_of_continuousAt`
- Mathlib.Order (8): `Filter.EventuallyEqSet.symm`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `Set.sdiff_self_inter`, `le_max_left`, `le_of_eq`
- Mathlib.Topology (9): `ContinuousAt.congr`, `ContinuousLinearMap.ext_ring`, `IsCompact.isClosed`, `IsOpen.mem_nhds`, `continuousAt_const`, `continuousOn_of_forall_continuousAt`, `continuousWithinAt_iff_continuousAt`, `isOpen_Ioo`, `isOpen_set_pi`

The proof also uses 134 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
