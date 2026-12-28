---
note: "Polar-Coordinates-Hausdorff-Measure"
lean_digest: "sha256:2acd013753b9de4287ce8ce6bee320c9224a02a61fe2784a066f0941f255b52a"
---

<!-- generated:start -->
# Proof of Polar coordinates with Hausdorff measure on spheres

The record of the Lean proof of [[Polar-Coordinates-Hausdorff-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.integrable_and_integral_eq_integral_sphere_euclideanHausdorffMeasure`, in `AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`
- `AnalysisBase.GeometricMeasure.ae_hasDerivAt_integral_ball_eq_integral_sphere_euclideanHausdorffMeasure`, in `AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Coarea-Integration-Over-Level-Sets]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `LinearMap.ext`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_smul`, `add_zero`, `map_add`, `mul_comm`, `mul_one`, `mul_pos_of_neg_of_neg`, `one_mul`, `one_smul`, `pow_one`, `smul_eq_mul`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (31): `ContinuousLinearEquiv.comp_fderiv`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.norm`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearMap.eq_adjoint_iff`, `Real.norm_of_nonneg`, `Real.sqrt_sq`, `differentiableAt_id`, `finrank_euclideanSpace_fin`, `hasDerivAt_id`, `lipschitzWith_one_norm`, `mem_ball_zero_iff`, `mem_sphere_zero_iff_norm`, `norm_fderiv_le_of_lipschitz`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_singleton`, `Set.ext`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.det_id`, `LinearMap.det_smul`
- Mathlib.MeasureTheory (30): `Homeomorph.measurableEmbedding`, `IsClosed.measurableSet`, `LinearIsometryEquiv.measurePreserving`, `LocallyIntegrable.ae_hasDerivAt_integral`, `MeasurableEmbedding.integral_map`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero`, `MeasureTheory.setIntegral_indicator`, `Set.Countable.ae_notMem`, `intervalIntegral.integral_of_le`, `measurableSet_Iio`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_ball`
- Mathlib.Order (10): `Filter.Eventually.mono`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioi_inter_Iio`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`, `not_lt`
- Mathlib.Topology (5): `Ioi_mem_nhds`, `Isometry.lipschitzWith`, `LipschitzWith.comp`, `Metric.isClosed_sphere`, `Metric.sphere_eq_empty_of_neg`

The proof also uses 355 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
