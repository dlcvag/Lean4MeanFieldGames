---
note: "Sphere-Measure-Is-Hausdorff-Measure"
lean_digest: "sha256:9ebe9c802cbb949db221cb2fccae29f8f682e4e01035d1044a58bfd98fc4fddf"
---

<!-- generated:start -->
# Proof of The sphere measure of Mathlib is Hausdorff measure

The record of the Lean proof of [[Sphere-Measure-Is-Hausdorff-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.euclideanHausdorffMeasure_restrict_sphere_eq_map_toSphere`, in `AnalysisBase.GeometricMeasure.PolarCoordinatesSphere`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Coarea-Formula-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `LinearMap.ext`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_smul`, `add_tsub_cancel_right`, `inv_mul_cancel₀`, `inv_ne_zero`, `map_add`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_one`, `mul_one_div_cancel`, `mul_pos_of_neg_of_neg`, `mul_pow`, `one_div`, `one_mul`, `one_pow`, `one_smul`, `pow_nonneg`, `pow_one`, `smul_eq_mul`, `smul_smul`, `sub_zero`, `zero_le_one`, `zero_lt_one`, `zero_pow`
- Mathlib.Analysis (36): `ContinuousLinearEquiv.comp_fderiv`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.norm`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearMap.eq_adjoint_iff`, `Real.norm_of_nonneg`, `Real.sqrt_sq`, `Real.toNNReal_eq_nnnorm_of_nonneg`, `coe_nnnorm`, `differentiableAt_id`, `finrank_euclideanSpace_fin`, `hasDerivAt_id`, `integral_pow`, `lipschitzWith_one_norm`, `mem_sphere_zero_iff_norm`, `norm_eq_of_mem_sphere`, `norm_fderiv_le_of_lipschitz`, `norm_inv`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Basic (8): `ENNReal.coe_pow`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_natCast`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pow`, `ENNReal.smul_def`, `NNReal.coe_pow`
- Mathlib.Data (10): `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_singleton`, `Set.eq_empty_of_forall_notMem`, `Set.ext`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_singleton_iff`, `Set.univ_inter`
- Mathlib.Geometry (1): `MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.det_id`, `LinearMap.det_smul`
- Mathlib.MeasureTheory (38): `Continuous.integrableOn_Icc`, `Continuous.measurable`, `Homeomorph.measurableEmbedding`, `IsClosed.measurableSet`, `LinearIsometryEquiv.measurePreserving`, `Measurable.ennreal_ofReal`, `Measurable.inv`, `Measurable.pow_const`, `Measurable.smul`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.subtype_image`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.Measure.toSphere_apply'`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measure_empty`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_congr_fun`, `Set.Countable.ae_notMem`, `intervalIntegral.integral_of_le`, `measurableSet_Ioo`, `measurableSet_lt`, `measurable_const`, `measurable_id`, `measurable_id'`, `measurable_norm`
- Mathlib.Order (8): `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`
- Mathlib.Topology (7): `Continuous.fun_const_smul`, `Ioi_mem_nhds`, `Isometry.lipschitzWith`, `LipschitzWith.comp`, `Metric.isClosed_sphere`, `continuous_pow`, `continuous_subtype_val`

The proof also uses 477 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
