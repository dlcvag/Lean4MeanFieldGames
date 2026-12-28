---
note: "Ball-Sobolev-Poincare"
lean_digest: "sha256:ac238386d1e41a8669c1a1179255e7ed2d9cdd340217ad6f094846d7e519914e"
---

<!-- generated:start -->
# Proof of Poincaré's inequality on balls with exponent $p^*$ for Sobolev functions

The record of the Lean proof of [[Ball-Sobolev-Poincare]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.ball_sobolev_poincare`, in `AnalysisBase.Sobolev.BallPoincareSobolevAvg`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lipschitz-Domain-Poincare-Sobolev]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (78): `Even.pow_nonneg`, `Fin.sum_univ_succ`, `Finset.sum_congr`, `Left.neg_nonpos_iff`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_cases`, `abs_inv`, `abs_le`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_pos`, `abs_sub_comm`, `abs_zero`, `add_nonneg`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_one`, `div_pos`, `eq_neg_of_add_eq_zero_left`, `even_two_mul`, `inv_mul_cancel₀`, `inv_nonneg`, `inv_pos_of_pos`, `le_div_iff₀`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_inv`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_add_eq_sub`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pos_iff_ne_zero`, `pow_le_one₀`, `pow_nonneg`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_smul`, `smul_sub`, `sq_abs`, `sq_eq_sq₀`, `sq_nonneg`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_zero`, `zero_add`, `zero_le_one'`, `zero_lt_one'`, `zero_smul`
- Mathlib.Analysis (105): `AffineIsometryEquiv.continuous`, `AffineIsometryEquiv.dist_map`, `AffineIsometryEquiv.symm_apply_apply`, `AffineIsometryEquiv.symm_apply_eq`, `ContDiff.comp_contDiffOn`, `ContDiffAt.comp`, `ContDiffAt.contDiffWithinAt`, `ContDiffAt.sub`, `ContDiffOn.continuousOn`, `ContDiffOn.differentiableOn`, `ContDiffOn.fderiv_of_isOpen`, `ContinuousAt.norm`, `ContinuousLinearMap.adjoint_inner_right`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.norm_id_le`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.isPreconnected`, `Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableOn.differentiableAt`, `ENNReal.inv_rpow`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.ofReal_rpow_of_pos`, `ENNReal.rpow_add`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_ne_top_of_nonneg`, `ENNReal.rpow_pos`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_sub`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivWithinAt.congr_of_eventuallyEq`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_add`, `HasFDerivAt.const_smul`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.hasFDerivWithinAt`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.coe_toAffineIsometryEquiv`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.inner_map_map`, `LinearIsometryEquiv.norm_map`, `NormedSpace.unbounded_univ`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.abs_le_sqrt`, `Real.enorm_eq_ofReal`, `Real.inv_rpow`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_one`, `Real.sqrt_le_iff`, `Submodule.reflection_sub`, `UniqueDiffWithinAt.eq_deriv`, `WithLp.ofLp_injective`, `WithLp.prod_norm_eq_of_L2`, `WithLp.prod_norm_sq_eq_of_L2`, `contDiffAt_const`, `contDiffAt_id`, `contDiffAt_norm`, `convex_ball`, `convex_segment`, `dist_add_dist_of_mem_segment`, `dist_eq_norm`, `dist_zero_right`, `exists_norm_eq`, `ext_inner_left`, `finrank_euclideanSpace`, `frontier_ball`, `hasDerivAt_id`, `hasFDerivAt_id`, `innerSL_apply_apply`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_zero_left`, `left_mem_segment`, `mem_ball_zero_iff`, `norm_add_sq_real`, `norm_eq_zero`, `norm_fderiv_le_of_lipschitz`, `norm_inner_le_norm`, `norm_inv`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_zero`, `real_inner_comm`, `right_mem_segment`, `uniqueDiffWithinAt_Ici`
- Mathlib.Basic (20): `ENNReal.add_ne_top`, `ENNReal.div_eq_inv_mul`, `ENNReal.inv_ne_top`, `ENNReal.mul_inv`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_le_mul_iff_left`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.one_le_ofReal`, `ENNReal.toReal_add`, `ENNReal.toReal_eq_toReal_iff'`, `ENNReal.toReal_inv`, `ENNReal.toReal_mul`, `ENNReal.toReal_natCast`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `NNReal.coe_one`
- Mathlib.Data (11): `Fin.cons_succ`, `Fin.cons_zero`, `Fintype.card_fin`, `Function.Injective.injOn`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.ne_univ_iff_exists_notMem`
- Mathlib.LinearAlgebra (2): `LinearMap.det_id`, `LinearMap.det_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (27): `Homeomorph.measurableEmbedding`, `Measurable.aemeasurable`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEmbedding.integral_map`, `MeasurableEmbedding.restrict_map`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Measure.addHaar_ball_of_pos`, `MeasureTheory.Measure.map_addHaar_smul`, `MeasureTheory.Measure.map_map`, `MeasureTheory.Measure.map_smul`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_smul`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.average_congr`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_smul_measure_of_ne_top`, `MeasureTheory.integral_smul_measure`, `MeasureTheory.laverage_eq`, `MeasureTheory.map_add_left_eq_self`, `MeasureTheory.measureReal_def`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.setAverage_eq`, `Metric.measure_ball_pos`
- Mathlib.Order (21): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.mono`, `Filter.Tendsto.congr'`, `Filter.Tendsto.mono_left`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_antisymm`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (58): `Bornology.IsBounded.closure`, `Bornology.IsBounded.subset`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousAt.eventually_lt`, `ContinuousAt.sub`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `Homeomorph.injective`, `Icc_mem_nhdsGE`, `IsClosed.mem_iff_infDist_zero`, `IsClosed.notMem_iff_infDist_pos`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_infDist_eq_dist`, `IsOpen.frontier_eq`, `IsOpen.mem_nhds`, `LipschitzOnWith.extend_real`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_le_add`, `Metric.eventually_nhds_iff_ball`, `Metric.infDist_le_dist_of_mem`, `Metric.infDist_le_infDist_add_dist`, `Metric.infDist_nonneg`, `Metric.isBounded_ball`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_ball`, `Metric.le_infDist`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_cthickening_of_dist_le`, `Metric.mem_sphere`, `Metric.nonempty_ball`, `Real.dist_eq`, `abs_dist_sub_le`, `continuousAt_const`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_nonneg`, `dist_self`, `frontier_subset_closure`, `interior_subset`, `intermediate_value_Icc`, `isClosed_closure`, `isClosed_frontier`, `isOpen_interior`, `isOpen_ne`, `mem_closure_iff_nhdsWithin_neBot`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`
- TauCeti.Analysis (2): `TauCeti.W1p.gradient_compL_ae`, `TauCeti.W1p.value_compL_ae`

The proof also uses 689 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
