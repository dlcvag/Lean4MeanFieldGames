---
note: "Vector-Measure-Fundamental-Lemma"
lean_digest: "sha256:40fc095c5f67f575d1d10d582951b44cc5576c7d297837c14b878bb41882edf0"
---

<!-- generated:start -->
# Proof of Fundamental lemma for vector measures

The record of the Lean proof of [[Vector-Measure-Fundamental-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.measure_eq_zero_of_test`, in `AnalysisBase.FunctionalAnalysis.VectorRieszOpen`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_zero`, `mul_le_mul'`, `one_mul`, `one_smul`, `sub_self`, `sub_zero`, `zero_sub`
- Mathlib.Analysis (6): `ContDiff.continuous`, `ContinuousLinearMap.opENorm_lsmul_le`, `Real.enorm_eq_ofReal`, `enorm_ne_zero`, `enorm_neg`, `enorm_zero`
- Mathlib.Basic (1): `ENNReal.ofReal_le_one`
- Mathlib.Data (6): `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.mem_sdiff`, `Set.subset_inter`, `Set.univ_inter`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (23): `Continuous.integrable_of_hasCompactSupport`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasurableSet.exists_isOpen_sdiff_lt`, `MeasurableSet.inter`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.VectorMeasure.enorm_integral_le_lintegral_enorm`, `MeasureTheory.VectorMeasure.enorm_measure_le_variation`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.integral_fun_sub`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.of_sdiff`, `MeasureTheory.VectorMeasure.of_union`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.integrable_const`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_ne_top`
- Mathlib.Order (5): `LE.le.trans`, `Set.inter_union_sdiff`, `Set.sdiff_subset_compl`, `disjoint_inf_sdiff`, `lt_irrefl`
- Mathlib.Topology (9): `IsCompact.exists_isOpen_closure_subset`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `subset_closure`

The proof also uses 222 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
