---
note: "Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient"
lean_digest: "sha256:7d96547f7328451751b2613a29c81aa2632f02bc3f3b252b2a108edd3b00ee2f"
---

<!-- generated:start -->
# Proof of Local Lipschitz continuity is equivalent to a locally essentially bounded weak gradient

The record of the Lean proof of [[Local-Lipschitz-Iff-Local-Bounded-Weak-Gradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.local_lipschitz_iff_local_bounded_weak_gradient`, in `AnalysisBase.Sobolev.LipschitzWeak`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Lipschitz-Weak-Gradient]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (40): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_ite_eq`, `Finset.sum_mul`, `Function.mem_support`, `Function.notMem_support`, `Pi.single_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `abs_mul_abs_self`, `add_le_add`, `add_zero`, `div_lt_div_iff₀`, `div_one`, `div_pos`, `half_le_self`, `half_pos`, `le_abs_self`, `le_of_mul_le_mul_right`, `map_sum`, `mul_assoc`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos`, `neg_apply`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_zsmul`, `right_ne_zero_of_mul`, `smul_eq_mul`, `sq`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (50): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.sub`, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, `ContDiffBump.contDiff_normed`, `ContDiffBump.continuous_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integrable_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `MeasureTheory.convolution_flip`, `MeasureTheory.convolution_precompR_apply`, `PiLp.ext`, `PiLp.inner_apply`, `Real.norm_of_nonneg`, `WithLp.ofLp_sum`, `coe_nnnorm`, `contDiff_const`, `contDiff_id`, `convex_ball`, `dist_eq_norm`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_self_eq_norm_sq_to_K`, `mem_ball_zero_iff`, `norm_add_le`, `norm_fderiv_le_of_lipschitz`, `norm_inner_le_norm`, `norm_mul`, `norm_nonneg`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tsupport_fderiv_subset`
- Mathlib.Basic (2): `NNReal.coe_le_coe`, `NNReal.coe_nonneg`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.EqOn.mono`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (35): `ContinuousLinearMap.integrable_comp`, `ContinuousOn.locallyIntegrableOn`, `IsClosed.measurableSet`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `MeasureTheory.Integrable.comp_sub_left`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.congr`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.Measure.measure_univ_ne_zero`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_neBot`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_iff_integrable_of_support_subset`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.locallyIntegrableOn_iff`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_null_of_locally_null`, `MeasureTheory.mem_ae_iff`, `MeasureTheory.norm_integral_le_of_norm_le`, `Metric.measure_ball_pos`
- Mathlib.Order (29): `Filter.Eventually.and`, `Filter.Eventually.filter_mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_atTop`, `Filter.eventually_iff`, `Filter.mp_mem`, `Filter.nonempty_of_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`
- Mathlib.Topology (45): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.map_smul`, `Filter.Tendsto.cauchySeq`, `Filter.Tendsto.dist`, `Filter.Tendsto.limUnder_eq`, `IsCompact.of_isClosed_subset`, `IsOpen.isLocallyClosed`, `IsOpen.mem_nhds`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.extend_real`, `LipschitzOnWith.of_dist_le_mul`, `LocallyLipschitzOn.continuousOn`, `LocallyLipschitzOn.exists_lipschitzOnWith_of_compact`, `LocallyLipschitzOn.mono`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.cauchySeq_iff`, `Metric.closedBall_subset_ball`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_closedBall`, `cauchySeq_tendsto_of_complete`, `closure_minimal`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_triangle4`, `exists_compact_between`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `inter_mem_nhdsWithin`, `interior_subset`, `isClosed_tsupport`, `isOpen_interior`, `le_of_tendsto`, `nhdsWithin_le_nhds`, `subset_tsupport`, `tendsto_nhds_unique`

The proof also uses 508 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
