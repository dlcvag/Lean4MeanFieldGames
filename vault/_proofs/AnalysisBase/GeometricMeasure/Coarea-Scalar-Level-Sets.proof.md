---
note: "Coarea-Scalar-Level-Sets"
lean_digest: "sha256:5095b9bcacd20a78f94abb9a8676882595d45a1bb58d7c6f19d84b31a09ff4fc"
---

<!-- generated:start -->
# Proof of Integration over level sets of a Lipschitz function

The record of the Lean proof of [[Coarea-Scalar-Level-Sets]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.lintegral_enorm_fderiv_eq_lintegral_euclideanHausdorffMeasure_preimage_singleton`, in `AnalysisBase.GeometricMeasure.ScalarCoarea`
- `AnalysisBase.GeometricMeasure.integrable_levelSet_div_and_integral_superlevelSet_eq`, in `AnalysisBase.GeometricMeasure.ScalarCoarea`
- `AnalysisBase.GeometricMeasure.ae_hasDerivAt_integral_superlevelSet`, in `AnalysisBase.GeometricMeasure.ScalarCoarea`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Coarea-Formula-Lipschitz]]
- [[Coarea-Integration-Over-Level-Sets]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `LinearMap.ext`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_smul`, `div_eq_mul_inv`, `div_le_div_of_nonneg_left`, `div_mul_cancel₀`, `map_add`, `map_zero`, `mul_comm`, `mul_one`, `neg_eq_zero`, `one_mul`, `pow_one`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (21): `ContinuousLinearEquiv.comp_fderiv`, `HasDerivAt.congr_deriv`, `HasDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearMap.eq_adjoint_iff`, `Real.sqrt_sq`, `enorm_zero`, `finrank_euclideanSpace_fin`, `hasDerivAt_const`, `measurable_fderiv`, `norm_div`, `norm_nonneg`, `norm_norm`, `ofReal_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Basic (3): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_pos`
- Mathlib.Data (6): `Nat.cast_zero`, `Set.countable_singleton`, `Set.eq_empty_of_forall_notMem`, `Set.ext`, `Set.mem_singleton_iff`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.det_id`, `LinearMap.det_smul`
- Mathlib.MeasureTheory (38): `Continuous.measurable`, `Homeomorph.measurableEmbedding`, `LinearIsometryEquiv.measurePreserving`, `LocallyIntegrable.ae_hasDerivAt_integral`, `Measurable.aestronglyMeasurable`, `Measurable.inv`, `Measurable.norm`, `MeasurableEmbedding.integral_map`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.Integrable.div_const`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_of_all`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_zero`, `MeasureTheory.measure_empty`, `MeasureTheory.setIntegral_congr_fun`, `Set.Countable.ae_notMem`, `ae_lt_of_lt_essInf`, `essInf_const`, `intervalIntegral.integral_Iic_sub_Iic`, `measurableSet_Iic`, `measurableSet_Ioi`
- Mathlib.Order (12): `Filter.isBounded_ge_of_bot`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.compl_Iic`, `exists_between`, `le_top`, `lt_irrefl`, `not_lt`
- Mathlib.Topology (4): `ContinuousLinearMap.ext`, `Isometry.lipschitzWith`, `LipschitzWith.comp`, `LipschitzWith.continuous`

The proof also uses 416 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
