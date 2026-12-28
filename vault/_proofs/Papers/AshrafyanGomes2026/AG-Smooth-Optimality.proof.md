---
note: "AG-Smooth-Optimality"
lean_digest: "sha256:00fdbb400ce4b8a93331101d940ccba3237182bb3860837544749f93a3103631"
---

<!-- generated:start -->
# Proof of Smooth sufficient condition for optimality (Proposition 5.8)

The record of the Lean proof of [[AG-Smooth-Optimality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.smooth_optimality`, in `Papers.AshrafyanGomes2026.SmoothOptimality`

## Prerequisites

### Used in the statement

- [[AG-Plane]]
- [[AG-Arclength]]
- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-A]]
- [[AG-TD2-Variation]]
- [[AG-Class-B]]
- [[AG-Lipschitz-Boundary]]
- [[AG-Dense-Assumptions]]
- [[AG-Outward-Normal]]
- [[AG-TD2-Measure]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Bounded-Variation]]
- [[BD-Derivative]]
- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Boundary-Trace-Definitions]]
- [[Bounded-Deformation]]
- [[Lipschitz-Outward-Normal-Definition]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Strong-Dual]]
- [[Outer-Unit-Normal]]

## Theorems used in the proof

- [[Interval-C1-Endpoint-Bound]]
- [[Lipschitz-Domain-Outward-Normal]]
- [[Lipschitz-Domain-Gauss-Green]]
- [[BD-Trace-Theorem]]
- [[AG-Energy-Reading]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (88): `Even.pow_nonneg`, `Fin.sum_univ_two`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_div`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_nonneg`, `Finset.sum_singleton`, `Function.mem_support`, `Function.support_comp_eq_preimage`, `Function.support_fun_zero`, `Function.support_mul_subset_right`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le_of_sq_le_sq`, `abs_mul`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_nonneg`, `abs_sub_comm`, `add_apply`, `add_comm`, `add_div`, `add_le_add`, `add_le_add_left`, `add_le_add_right`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_le_one`, `div_one`, `even_two_mul`, `finsum_eq_sum_of_fintype`, `half_lt_self`, `half_pos`, `inv_one`, `inv_pos_of_pos`, `le_abs_self`, `le_self_add`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_mul_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `pow_pos`, `pow_zero`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_self`, `sub_zero`, `sum_apply`, `vadd_eq_add`, `zero_add`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_pow`
- Mathlib.Analysis (126): `AffineIsometryEquiv.apply_symm_apply`, `AffineIsometryEquiv.continuous`, `AffineIsometryEquiv.injective`, `AffineIsometryEquiv.map_vadd`, `AffineIsometryEquiv.symm_apply_apply`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.mul`, `ContDiffOn.contDiffAt`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `Continuous.rpow_const`, `Continuous.sqrt`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.lipschitz`, `ContinuousLinearMap.opNorm_lsmul_le`, `Differentiable.smul_const`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_add_le_mul_rpow_add_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `EuclideanSpace.dist_eq`, `EuclideanSpace.norm_eq`, `EuclideanSpace.norm_sq_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasGradientAt.gradient`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `PiLp.enorm_apply_le`, `PiLp.ext`, `PiLp.norm_apply_le`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.one_rpow`, `Real.pi_pos`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.sq_sqrt`, `Real.sqrt_eq_one`, `Real.sqrt_le_iff`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_one`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `WithLp.continuous_fst`, `WithLp.continuous_snd`, `WithLp.measurable_toLp`, `WithLp.ofLp_injective`, `WithLp.prod_continuous_toLp`, `WithLp.prod_dist_eq_of_L2`, `WithLp.prod_norm_eq_of_L2`, `abs_norm`, `ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `contDiffAt_const`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_infty`, `contDiff_infty_iff_fderiv`, `deriv_zero_of_not_differentiableAt`, `differentiableAt_const`, `differentiable_id`, `enorm_add_le`, `enorm_mul`, `enorm_ne_top`, `enorm_one`, `enorm_smul`, `enorm_zero`, `fderiv_clm_apply`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `fderiv_mul`, `fderiv_of_notMem_tsupport`, `fderiv_zero_of_not_differentiableAt`, `finrank_euclideanSpace`, `finrank_euclideanSpace_fin`, `hasDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `minSmoothness_of_isRCLikeNormedField`, `norm_innerSL_le`, `norm_zero`, `ofReal_norm`, `support_fderiv_subset`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (28): `ENNReal.add_lt_top`, `ENNReal.add_ne_top`, `ENNReal.coe_ne_top`, `ENNReal.div_lt_top`, `ENNReal.div_self`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.mul_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_le_of_le_toReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.one_ne_top`, `ENNReal.smul_def`, `ENNReal.sum_lt_top`, `ENNReal.sum_ne_top`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_sum`, `NNReal.coe_nonneg`, `NNReal.coe_one`
- Mathlib.Data (28): `Finset.card_singleton`, `Finset.mem_univ`, `Finset.univ_unique`, `Fintype.card_unique`, `Function.Injective.preimage_image`, `Matrix.cons_val_fin_one`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.doubleFactorial.eq_2`, `Prod.mk.eta`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_image`, `Set.image_inter`, `Set.image_mono`, `Set.image_preimage_eq_inter_range`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_iUnion₂`, `Set.mem_image_of_mem`, `Set.mem_preimage`, `Set.mem_range_self`, `Set.mem_sdiff`, `Set.mem_union`, `Set.preimage_compl`, `Set.subset_inter`, `Set.union_subset`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Geometry (5): `ContMDiffMap.contMDiff`, `SmoothPartitionOfUnity.exists_isSubordinate`, `SmoothPartitionOfUnity.sum_eq_one`, `contMDiff_iff_contDiff`, `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Matrix.cons_val'`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (117): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `ContinuousOn.integrableOn_compact`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `Homeomorph.measurableEmbedding`, `InnerProductSpace.volume_ball_of_dim_odd`, `IsClosed.measurableSet`, `IsOpen.measurableSet`, `IsometryEquiv.measurePreserving_hausdorffMeasure`, `LinearIsometryEquiv.measurePreserving`, `LipschitzWith.hausdorffMeasure_image_le`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.indicator`, `Measurable.pow_const`, `MeasurableEmbedding.integrable_map_iff`, `MeasurableEmbedding.integrable_map_vectorMeasure`, `MeasurableEmbedding.integral_map`, `MeasurableEmbedding.integral_map_vectorMeasure`, `MeasurableEmbedding.restrict_map`, `MeasurableEmbedding.variation_map`, `MeasurableSet.compl`, `MeasurableSet.preimage`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Ioc_ae_eq_Icc`, `MeasureTheory.Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure`, `MeasureTheory.Measure.hausdorffMeasure.congr_simp`, `MeasureTheory.Measure.isAddLeftInvariant_eq_smul`, `MeasureTheory.Measure.le_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.lintegral_comp`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.enorm_measure_le_variation`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.integral_congr_ae`, `MeasureTheory.VectorMeasure.integral_continuousLinearMap_comp`, `MeasureTheory.VectorMeasure.integral_eq_setToFun`, `MeasureTheory.VectorMeasure.integral_finsetSum_cbm`, `MeasureTheory.VectorMeasure.integral_smul_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_zero`, `MeasureTheory.VectorMeasure.mapRange_apply`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.smul_apply`, `MeasureTheory.VectorMeasure.variation_le_of_forall_enorm_le`, `MeasureTheory.VectorMeasure.variation_sub_le`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.cbmApplyMeasure_apply`, `MeasureTheory.dominatedFinMeasAdditive_cbmApplyMeasure`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_div`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_finset_sum`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_map`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_lt_top`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.setLIntegral_congr`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_const`, `MeasureTheory.setLIntegral_mono'`, `MeasureTheory.setLIntegral_one`, `MeasureTheory.setToFun_congr_measure_of_integrable`, `MeasureTheory.transpose_eq_cbmApplyMeasure`, `MeasureTheory.volume_preserving_finTwoArrow`, `WithLp.volume_preserving_toLp`, `measurableSet_Icc`, `measurableSet_Ioc`
- Mathlib.Order (36): `Eq.ge`, `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr`, `Filter.Tendsto.mono_left`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Ne.lt_top`, `Set.mem_iUnion`, `bot_le`, `iSup_le`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_max_of_lt_left`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `not_le`, `not_lt`, `top_le_iff`
- Mathlib.Topology (91): `Bornology.IsBounded.closure`, `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.continuousOn`, `Continuous.fun_pow`, `Continuous.fun_smul`, `Continuous.inv₀`, `Continuous.max`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.injective`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.smul_apply`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `HasCompactSupport.add`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.comp_isClosedEmbedding`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.smul_right`, `HasCompactSupport.sub`, `HasCompactSupport.zero`, `Homeomorph.image_closure`, `Homeomorph.image_frontier`, `Homeomorph.isClosedEmbedding`, `Homeomorph.isOpenMap`, `Homeomorph.preimage_closure`, `IsClosed.closure_eq`, `IsClosed.union`, `IsCompact.elim_finite_subcover`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.frontier_eq`, `IsOpen.inter`, `IsOpen.mem_nhds`, `IsOpen.mem_nhdsSet`, `LipschitzWith.comp`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.isBounded_image`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.isBounded_ball`, `Metric.isClosed_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `Real.dist_eq`, `closure_lt_subset_le`, `closure_minimal`, `closure_mono`, `continuous_add`, `continuous_const`, `continuous_id`, `continuous_id'`, `dist_nonneg`, `exists_isOpen_superset_and_isCompact_closure`, `frontier_inter_open_inter`, `frontier_subset_closure`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isClosed_eq`, `isClosed_frontier`, `isClosed_tsupport`, `isOpen_lt`, `mem_closure_of_tendsto`, `nhdsWithin_le_nhds`, `notMem_tsupport_iff_eventuallyEq`, `self_mem_nhdsWithin`, `squeeze_zero`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_comp_subset_preimage`, `tsupport_mul_subset_left`

The proof also uses 854 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
