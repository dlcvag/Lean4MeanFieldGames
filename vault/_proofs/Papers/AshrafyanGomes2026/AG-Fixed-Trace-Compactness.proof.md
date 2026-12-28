---
note: "AG-Fixed-Trace-Compactness"
lean_digest: "sha256:44a18cd4fbe49e9d9bc165bf880954bd1cc91ba79e5d318283539ea748db6406"
---

<!-- generated:start -->
# Proof of Compactness with a fixed trace (Claim in Section 4.4)

The record of the Lean proof of [[AG-Fixed-Trace-Compactness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.fixedTrace_compactness`, in `Papers.AshrafyanGomes2026.TraceCompactness`

## Prerequisites

### Used in the statement

- [[AG-Plane]]
- [[AG-Lipschitz-Boundary]]
- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Variation]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W11-Convergence]]
- [[AG-W110]]

### Used only in the proof

- [[Notation]]
- [[AG-BD-Pairing]]
- [[AG-BD-Variation]]
- [[AG-BD-Norm]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]
- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[AG-BD-Norm-Identity]]
- [[BD-Compact-Embedding]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (50): `Fin.sum_univ_two`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_singleton`, `Function.support_comp_eq_preimage`, `Function.support_fun_neg`, `Pi.sub_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_sub`, `abs_zero`, `add_le_add`, `add_nonneg`, `add_zero`, `div_lt_one`, `div_one`, `div_pos`, `le_abs_self`, `le_add_self`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_add_rev`, `neg_eq_zero`, `neg_le_abs`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_one`, `sq_abs`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg_eq_add`, `sub_self`, `sub_zero`
- Mathlib.Analysis (49): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.neg`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.lipschitzWith`, `DifferentiableAt.hasFDerivAt`, `EuclideanSpace.dist_eq`, `EuclideanSpace.norm_eq`, `HasCompactSupport.fderiv_apply`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.injective`, `PiLp.ext`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.abs_le_sqrt`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `WithLp.ofLp_injective`, `WithLp.prod_norm_eq_of_L2`, `contDiff_const`, `contDiff_infty_iff_fderiv`, `dist_eq_norm`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `mem_closedBall_zero_iff`, `norm_fst_le`, `norm_nonneg`, `ofReal_norm`, `tendsto_iff_norm_sub_tendsto_zero`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (8): `ENNReal.add_lt_top`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.toReal_ofReal`, `ENNReal.zero_ne_top`, `NNReal.coe_one`, `not_and_or`
- Mathlib.Data (10): `Finset.card_singleton`, `Finset.univ_unique`, `Function.Injective.preimage_image`, `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.ext`, `Set.image_image`, `Set.image_inter`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (63): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `ContinuousLinearMap.integrable_comp`, `ContinuousOn.integrableOn_Icc`, `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `Homeomorph.measurableEmbedding`, `IsOpen.measurableSet`, `MeasurableEmbedding.integrable_map_iff`, `MeasurableEmbedding.integral_map`, `MeasurableEmbedding.lintegral_map`, `MeasurableEmbedding.restrict_map`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.norm_toL1_eq_lintegral_enorm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Integrable.toL1_coeFn`, `MeasureTheory.Integrable.toL1_sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_of_nonneg`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_norm_eq_lintegral_enorm`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.volume_preserving_finTwoArrow`, `Real.volume_Icc`, `Real.volume_real_Icc_of_le`, `intervalIntegral.abs_integral_le_integral_abs`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `Set.mem_Icc`, `iSup_le`, `le_iSup_of_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_le`
- Mathlib.Topology (35): `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.injective`, `ENNReal.tendsto_toReal`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.neg`, `HasCompactSupport.comp_isClosedEmbedding`, `HasCompactSupport.comp_left`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `Homeomorph.image_frontier`, `Homeomorph.isClosedEmbedding`, `Homeomorph.isOpenMap`, `Homeomorph.preimage_closure`, `LipschitzWith.comp`, `LipschitzWith.isBounded_image`, `LipschitzWith.of_dist_le_mul`, `Metric.cauchySeq_iff`, `Metric.tendsto_atTop`, `Real.dist_eq`, `cauchySeq_tendsto_of_complete`, `continuous_const`, `continuous_id'`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_nhds_unique`

The proof also uses 560 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
