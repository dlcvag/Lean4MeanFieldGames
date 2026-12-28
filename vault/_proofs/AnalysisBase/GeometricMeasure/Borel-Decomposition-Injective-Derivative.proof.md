---
note: "Borel-Decomposition-Injective-Derivative"
lean_digest: "sha256:e79c98ef7064d372df9a558c94fd9d8339cc2b82b1b5f64db7c79ffc43433f44"
---

<!-- generated:start -->
# Proof of Borel decomposition of the set where the derivative of a Lipschitz map is injective

The record of the Lean proof of [[Borel-Decomposition-Injective-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.GeometricMeasure.exists_borel_decomposition_injective_deriv`, in `AnalysisBase.GeometricMeasure.InjectiveDerivativeDecomposition`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Jacobian-Adjoint-Injective-Case]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (59): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `LinearMap.comp.congr_simp`, `LinearMap.congr_fun`, `LinearMap.ext`, `LinearMap.ker_eq_bot`, `LinearMap.ker_eq_bot'`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_nonneg`, `add_sub_cancel`, `conj_trivial`, `div_one`, `div_pos`, `exists_nat_one_div_lt`, `half_pos`, `inv_lt_one_of_one_lt₀`, `inv_mul_eq_div`, `inv_nonneg`, `inv_pos`, `inv_pow`, `ite_smul`, `le_div_iff₀`, `map_inv₀`, `map_sub`, `map_sum`, `map_zero`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_neg_of_pos`, `neg_sub`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_le_pow_left₀`, `pow_nonneg`, `smul_smul`, `sq_eq_sq₀`, `sub_apply`, `sub_eq_zero`, `sub_nonneg`, `sub_nonpos`, `sub_pos_of_lt`, `sub_self`, `sub_sub_cancel`, `zero_smul`
- Mathlib.Analysis (49): `Asymptotics.IsLittleO.def`, `Continuous.clm_apply`, `Continuous.norm`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.isLittleO`, `IsBoundedBilinearMap.continuous`, `LinearIsometry.inner_map_map`, `LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis`, `LinearMap.adjoint_inner_left`, `LinearMap.adjoint_inner_right`, `LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume`, `LinearMap.exists_antilipschitzWith`, `LinearMap.normDet_comp_of_finrank_eq`, `LinearMap.normDet_eq_abs_det`, `LinearMap.normDet_ne_zero_tfae`, `LinearMap.normDet_nonneg`, `Orthonormal.comp`, `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, `Orthonormal.inner_eq_zero`, `OrthonormalBasis.coe_toBasis_repr`, `OrthonormalBasis.orthonormal`, `OrthonormalBasis.repr_self`, `OrthonormalBasis.sum_repr'`, `PiLp.ext`, `PiLp.single_apply`, `WithLp.addEquiv_apply`, `WithLp.linearEquiv_apply`, `abs_norm_sub_norm_le`, `dist_eq_norm`, `dist_zero_right`, `ext_inner_right`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `inner_smul_left`, `inner_smul_right`, `isBoundedBilinearMap_apply`, `measurableSet_of_differentiableAt`, `measurable_fderiv`, `norm_add_le`, `norm_le_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_sub_le`, `norm_zero`, `orthonormal_iff_ite`, `real_inner_comm`, `real_inner_self_eq_norm_sq`, `sum_inner`
- Mathlib.Basic (11): `ENNReal.coe_mul`, `ENNReal.mul_le_mul_iff_left`, `ENNReal.ofReal_coe_nnreal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_pow`, `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_inv`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `exists_surjective_nat`, `imp_iff_not_or`
- Mathlib.Data (21): `Fintype.card_fin`, `Function.Embedding.nonempty_of_card_le`, `Function.Surjective.iUnion_comp`, `List.TFAE.out`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.to_subtype`, `Set.InjOn.leftInvOn_invFunOn`, `Set.InjOn.mono`, `Set.ext`, `Set.image_congr`, `Set.image_empty`, `Set.image_id'`, `Set.image_image`, `Set.image_mono`, `Set.injOn_empty`, `Set.mem_inter_iff`, `Set.mem_union`, `Set.notMem_empty`, `Set.ofPred_forall`
- Mathlib.Geometry (1): `InnerProductSpace.euclideanHausdorffMeasure_eq_volume`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Module.Basis.constr_apply_fintype`, `Module.Basis.ext`, `Module.End.HasEigenvector.apply_eq_smul`
- Mathlib.Logic (3): `Function.Embedding.injective`, `Function.Injective.extend_apply`, `Function.leftInverse_invFun`
- Mathlib.MeasureTheory (26): `Continuous.measurable`, `ContinuousLinearMap.measurable`, `IsClosed.measurableSet`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.const_sub`, `Measurable.dist`, `Measurable.fun_comp`, `Measurable.fun_sub`, `Measurable.norm`, `Measurable.prodMk`, `Measurable.sub`, `MeasurableSet.biInter`, `MeasurableSet.compl`, `MeasurableSet.disjointed`, `MeasurableSet.empty`, `MeasurableSet.inter`, `MeasurableSet.preimage`, `MeasurableSet.union`, `MeasureTheory.measure_ball_lt_top`, `Metric.measure_ball_pos`, `measurableSet_le`, `measurableSet_lt`, `measurable_const`, `measurable_id`, `measurable_id'`
- Mathlib.Order (19): `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_iInter`, `Set.mem_iUnion`, `disjoint_disjointed`, `disjointed_subset`, `iUnion_disjointed`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (26): `AntilipschitzWith.le_mul_dist`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.fun_sub`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.injective`, `ContinuousLinearEquiv.symm_apply_apply`, `ContinuousLinearMap.ext`, `Dense.exists_dist_lt`, `Dense.open_subset_closure_inter`, `IsClosed.inter`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.mono`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `TopologicalSpace.exists_countable_dense`, `closure_minimal`, `continuous_const`, `continuous_id'`, `dist_triangle_right`, `isClosed_iInter`, `isClosed_le`
- TauCeti.Analysis (1): `ContinuousLinearMap.continuous_normDet`
- TauCeti.MeasureTheory (1): `LipschitzOnWith.euclideanHausdorffMeasure_image_le`

The proof also uses 570 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
