---
note: "Linear-Coarea-Formula"
lean_digest: "sha256:0ebfe49cdd8662f4c311ce8de54cdaeb45eeb22bc75f869350bbb3ac53bdad52"
---

<!-- generated:start -->
# Proof of Coarea formula for linear maps

The record of the Lean proof of [[Linear-Coarea-Formula]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lintegral_euclideanHausdorffMeasure_inter_preimage_singleton`, in `AnalysisBase.Lp.LinearCoarea`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Jacobian-Adjoint-Surjective-Case]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `LinearMap.comp_apply`, `LinearMap.ext`, `LinearMap.id_apply`, `LinearMap.map_coe_ker`, `LinearMap.mem_ker`, `Real.ringHom_apply`, `abs_nonneg`, `abs_zero`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `conj_trivial`, `div_one`, `inv_inv`, `inv_ne_zero`, `ite_smul`, `map_add`, `map_inv₀`, `map_sub`, `map_sum`, `mul_inv_cancel₀`, `one_mul`, `one_ne_zero`, `one_smul`, `smul_add`, `smul_eq_mul`, `smul_smul`, `sq_eq_sq₀`, `sub_self`, `zero_add`, `zero_smul`
- Mathlib.Analysis (32): `LinearIsometry.inner_map_map`, `LinearMap.IsSymmetric.adjoint_eq`, `LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis`, `LinearMap.adjoint_adjoint`, `LinearMap.adjoint_comp`, `LinearMap.adjoint_inner_left`, `LinearMap.adjoint_inner_right`, `Orthonormal.comp`, `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, `Orthonormal.inner_eq_zero`, `OrthonormalBasis.coe_toBasis_repr`, `OrthonormalBasis.orthonormal`, `OrthonormalBasis.repr_self`, `OrthonormalBasis.sum_repr'`, `PiLp.single_apply`, `Real.sqrt_sq`, `Submodule.norm_coe`, `WithLp.addEquiv_apply`, `WithLp.linearEquiv_apply`, `WithLp.ofLp_injective`, `WithLp.prod_norm_sq_eq_of_L2`, `dist_eq_norm`, `ext_inner_right`, `inner_smul_left`, `inner_smul_right`, `inner_zero_right`, `norm_add_sq_real`, `norm_nonneg`, `orthonormal_iff_ite`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `sum_inner`
- Mathlib.Basic (1): `ENNReal.ofReal_zero`
- Mathlib.Data (7): `Fintype.card_fin`, `Function.Embedding.nonempty_of_card_le`, `Set.ext`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_singleton_iff`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.measure_preimage_equiv`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.symm`, `MeasureTheory.MeasurePreserving.trans`
- Mathlib.Geometry (2): `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`, `Isometry.euclideanHausdorffMeasure_image`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (7): `LinearEquiv.det_coe_symm`, `LinearEquiv.finrank_eq`, `LinearMap.range_lt_top_of_det_eq_zero`, `Module.Basis.constr_apply_fintype`, `Module.Basis.ext`, `Module.End.HasEigenvector.apply_eq_smul`, `Module.finrank_prod`
- Mathlib.Logic (2): `Function.Embedding.injective`, `Function.Injective.extend_apply`
- Mathlib.MeasureTheory (22): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.congr`, `Homeomorph.measurableEmbedding`, `LinearIsometryEquiv.measurePreserving`, `Measurable.aemeasurable`, `MeasurableEmbedding.lintegral_map`, `MeasureTheory.Measure.LinearMap.quasiMeasurePreserving`, `MeasureTheory.Measure.addHaar_submodule`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar`, `MeasureTheory.Measure.prod_apply₀`, `MeasureTheory.NullMeasurableSet.preimage`, `MeasureTheory.ae_iff`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.measure_congr`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono_null`, `WithLp.volume_preserving_symm_measurableEquiv_toLp_prod`, `measurable_const`, `measurable_measure_prodMk_left`
- Mathlib.Order (7): `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEqSet.symm`, `Filter.eventuallyEqSet_iff`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`
- Mathlib.Topology (3): `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.symm_apply_apply`, `Isometry.of_dist_eq`

The proof also uses 422 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
