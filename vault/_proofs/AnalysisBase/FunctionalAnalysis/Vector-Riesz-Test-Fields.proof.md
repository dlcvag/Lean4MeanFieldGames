---
note: "Vector-Riesz-Test-Fields"
lean_digest: "sha256:e113a9c2f828b8d548c8cf20d4dcd6a8311870ef317115fa2d37711b4e5ec735"
---

<!-- generated:start -->
# Proof of Riesz representation by test fields on an open set

The record of the Lean proof of [[Vector-Riesz-Test-Fields]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.vector_riesz_open`, in `AnalysisBase.FunctionalAnalysis.VectorRieszOpen`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Vector-Measure-Fundamental-Lemma]]
- [[Vector-Riesz-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_ite_eq`, `Pi.single_apply`, `Real.ringHom_apply`, `add_zero`, `map_sum`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `sub_eq_zero`, `sum_apply`, `zero_le`
- Mathlib.Analysis (13): `ContDiff.continuous`, `ContDiff.smul`, `ContinuousLinearMap.opNorm_le_bound`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `WithLp.ofLp_sum`, `contDiff_const`, `exists_extension_norm_eq`, `norm_innerSL_le`, `norm_nonneg`
- Mathlib.Basic (5): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_nonneg`
- Mathlib.Data (1): `Set.subset_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (18): `Continuous.integrable_of_hasCompactSupport`, `IsOpen.measurableSet`, `MeasurableSet.compl`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_zero`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.VectorMeasure.variation_sub_le`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`
- Mathlib.Order (7): `Eq.le`, `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_lt`, `Set.compl_inter_self`, `le_antisymm`, `ne_top_of_le_ne_top`
- Mathlib.Topology (12): `BoundedContinuousFunction.coe_sum`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.ext`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.comp`, `Continuous.smul`, `ContinuousLinearMap.ext`, `HasCompactSupport.comp_left`, `HasCompactSupport.smul_right`, `continuous_const`, `image_eq_zero_of_notMem_tsupport`, `tsupport_smul_subset_left`

The proof also uses 272 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
