---
note: "Distance-Level-Sets-Measure"
lean_digest: "sha256:1cee7d7ab7b117392e2db6f67e00ab724fa13427b1c28faff04cce1f9443802b"
---

<!-- generated:start -->
# Proof of Level sets of distance functions and the measure of a shell

The record of the Lean proof of [[Distance-Level-Sets-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.lintegral_euclideanHausdorffMeasure_levelSet_infDist`, in `AnalysisBase.GeometricMeasure.DistanceLevelSets`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Coarea-Formula-Lipschitz]]
- [[Distance-Function-Gradient-Norm-One]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `LinearMap.ext`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_smul`, `map_add`, `mul_comm`, `mul_one`, `one_mul`, `pow_one`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `zero_tsub`
- Mathlib.Analysis (14): `ContinuousLinearEquiv.comp_fderiv`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearMap.eq_adjoint_iff`, `Real.sqrt_sq`, `finrank_euclideanSpace_fin`, `norm_nonneg`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.eq_empty_of_forall_notMem`, `Set.ext`, `Set.univ_inter`
- Mathlib.Geometry (2): `MeasureTheory.Measure.euclideanHausdorffMeasure.congr_simp`, `MeasureTheory.Measure.euclideanHausdorffMeasure_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.det_id`, `LinearMap.det_smul`
- Mathlib.MeasureTheory (16): `Homeomorph.measurableEmbedding`, `IsClosed.measurableSet`, `LinearIsometryEquiv.measurePreserving`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.measure_empty`, `MeasureTheory.setLIntegral_congr_fun`, `Real.volume_Icc`, `measurableSet_Icc`
- Mathlib.Order (2): `Filter.mp_mem`, `Filter.univ_mem'`
- Mathlib.Topology (7): `Isometry.lipschitzWith`, `LipschitzWith.comp`, `LipschitzWith.continuous`, `Metric.infDist_zero_of_mem`, `Metric.lipschitz_infDist_pt`, `continuous_const`, `isClosed_le`

The proof also uses 297 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
