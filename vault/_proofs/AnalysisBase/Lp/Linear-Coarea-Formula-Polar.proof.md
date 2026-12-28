---
note: "Linear-Coarea-Formula-Polar"
lean_digest: "sha256:97b770d2ba95e8a9ad91ff7659690018dc901585f4f4579b17e866a90ea84f2c"
---

<!-- generated:start -->
# Proof of Coarea formula for linear maps (polar form)

The record of the Lean proof of [[Linear-Coarea-Formula-Polar]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton_of_polar`, in `AnalysisBase.Lp.LinearCoarea`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `LinearMap.comp_apply`, `LinearMap.id_apply`, `LinearMap.map_coe_ker`, `LinearMap.mem_ker`, `abs_zero`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `inv_inv`, `inv_ne_zero`, `map_add`, `map_sub`, `smul_add`, `smul_eq_mul`, `sq_eq_sq₀`, `sub_self`, `zero_add`
- Mathlib.Analysis (10): `LinearMap.adjoint_inner_left`, `LinearMap.adjoint_inner_right`, `Submodule.norm_coe`, `WithLp.ofLp_injective`, `WithLp.prod_norm_sq_eq_of_L2`, `dist_eq_norm`, `inner_zero_right`, `norm_add_sq_real`, `norm_nonneg`, `real_inner_self_eq_norm_sq`
- Mathlib.Basic (1): `ENNReal.ofReal_zero`
- Mathlib.Data (5): `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_singleton_iff`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.measure_preimage_equiv`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.symm`, `MeasureTheory.MeasurePreserving.trans`
- Mathlib.Geometry (2): `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, `Isometry.euclideanHausdorffMeasure_image`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `LinearEquiv.det_coe_symm`, `LinearEquiv.finrank_eq`, `LinearMap.range_lt_top_of_det_eq_zero`, `Module.finrank_prod`
- Mathlib.MeasureTheory (22): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.congr`, `Homeomorph.measurableEmbedding`, `LinearIsometryEquiv.measurePreserving`, `Measurable.aemeasurable`, `MeasurableEmbedding.lintegral_map`, `MeasureTheory.Measure.LinearMap.quasiMeasurePreserving`, `MeasureTheory.Measure.addHaar_submodule`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`, `MeasureTheory.Measure.prod_apply₀`, `MeasureTheory.NullMeasurableSet.preimage`, `MeasureTheory.ae_iff`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono_null`, `WithLp.volume_preserving_symm_measurableEquiv_toLp_prod`, `measurable_const`, `measurable_measure_prodMk_left`
- Mathlib.Order (7): `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEqSet.symm`, `Filter.eventuallyEqSet_iff`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`
- Mathlib.Topology (3): `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.symm_apply_apply`, `Isometry.of_dist_eq`

The proof also uses 310 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
