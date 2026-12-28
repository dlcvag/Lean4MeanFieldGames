---
note: "AG-Disk-Saddle-Attained"
lean_digest: "sha256:1bae0beb205d47ae2a3b85a02abb632c4870189d30f691107489fd102295c7e9"
---

<!-- generated:start -->
# Proof of The saddle problem on a disk has a minimizer (Section 6.4)

The record of the Lean proof of [[AG-Disk-Saddle-Attained]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.diskSaddle_min_attained`, in `Papers.AshrafyanGomes2026.DiskSaddleMin`
- `CrowdCollision.kernelProj_diskFamily`, in `Papers.AshrafyanGomes2026.DiskSaddleMin`

## Prerequisites

### Used in the statement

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
- [[AG-Plane]]
- [[AG-Lipschitz-Boundary]]
- [[AG-Dense-Assumptions]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Disk-Projection]]
- [[AG-Kernel-Projection]]
- [[AG-Saddle-Disk]]

### Used only in the proof

- [[Notation]]
- [[AG-Arclength]]
- [[AG-TD2-Pointwise]]
- [[AG-Collision-Intensity]]
- [[AG-Kernel-Polynomial]]
- [[AG-Outward-Normal]]
- [[AG-TD2-Measure]]
- [[AG-TD2-Vanishes]]
- [[AG-Zero-Trace-Kernel]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[AG-Energy-Reading]]
- [[AG-Disk-Saddle]]
- [[AG-Relaxed-Existence]]
- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (114): `AddHom.mk.congr_simp`, `Even.pow_nonneg`, `Fin.sum_univ_four`, `Fin.sum_univ_two`, `Finset.sum_congr`, `Function.mem_support`, `Function.support_mul_subset_right`, `LinearEquiv.mk.congr_simp`, `LinearMap.mk.congr_simp`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.sub_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Submodule.add_mem`, `Submodule.smul_mem`, `abs_add_le`, `abs_add_three`, `abs_le`, `abs_lt`, `abs_lt_of_sq_lt_sq`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub_comm`, `abs_two`, `abs_zero`, `add_div`, `add_le_add`, `add_lt_add_of_le_of_lt`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_sub_cancel_left`, `add_zero`, `div_eq_zero_iff`, `div_le_div_of_nonneg_right`, `div_le_div₀`, `div_le_one`, `div_lt_div_iff₀`, `div_lt_div_of_pos_right`, `div_lt_iff_of_neg`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `div_pow`, `div_self`, `even_two_mul`, `exists_nat_gt`, `exists_nat_one_div_lt`, `half_le_self`, `half_pos`, `inv_pos_of_pos`, `le_abs_self`, `le_div_iff₀`, `map_add`, `map_sub`, `map_zero`, `mul_add`, `mul_comm`, `mul_eq_zero`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `mul_sub`, `neg_apply`, `neg_div`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_sq`, `one_div`, `one_div_nonneg`, `one_lt_two`, `one_mul`, `one_ne_zero`, `pow_eq_zero_iff`, `pow_le_pow_left₀`, `pow_ne_zero`, `pow_one`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_add_cancel_left`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_le`, `zero_lt_one`, `zero_pow`, `zero_sub`
- Mathlib.Analysis (147): `AffineIsometryEquiv.continuous`, `AffineIsometryEquiv.injective`, `AffineIsometryEquiv.linearIsometryEquiv_mk'`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fst`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.snd`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.div`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearMap.precompR_apply`, `Convex.contractibleSpace`, `Convex.isConnected`, `Convex.isPreconnected`, `Convex.linear_preimage`, `Differentiable.add_const`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.fst`, `Differentiable.fun_add`, `Differentiable.fun_pow`, `Differentiable.snd`, `Differentiable.sub`, `DifferentiableAt.add_const`, `DifferentiableAt.const_mul`, `DifferentiableAt.fst`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.snd`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `EuclideanSpace.dist_eq`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.convolutionExists_right`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.mul`, `HasDerivAt.pow`, `HasDerivAt.prodMk`, `HasDerivAt.sqrt`, `HasDerivAt.sub`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_sub`, `HasFDerivAt.fderiv`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `IsOpen.exists_eq_add_of_fderiv_eq`, `IsOpen.exists_is_const_of_fderiv_eq_zero`, `LinearIsometryEquiv.mk.congr_simp`, `MeasureTheory.ConvolutionExistsAt.integrable`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.convolution_eq_swap`, `MeasureTheory.convolution_lsmul`, `NormedSpace.unbounded_univ`, `PiLp.ext`, `Prod.norm_def`, `Real.enorm_of_nonneg`, `Real.lt_sqrt`, `Real.norm_ofNat`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt'`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `StarConvex.isPathConnected`, `contDiffAt_const`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_infty_iff_fderiv`, `convex_ball`, `deriv_const'`, `differentiableAt_const`, `differentiableAt_id`, `differentiable_id`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `enorm_ne_top`, `fderiv_clm_apply`, `fderiv_const_mul`, `fderiv_fun_const`, `fderiv_fun_mul`, `fderiv_fun_neg`, `fderiv_fun_sub`, `fderiv_zero`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_id'`, `hasDerivAt_pow`, `hasFDerivAt_id`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `minSmoothness_of_isRCLikeNormedField`, `norm_div`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `support_fderiv_subset`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (15): `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `Real.coe_toNNReal`, `not_and_or`
- Mathlib.Data (21): `Matrix.cons_val_fin_one`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`, `Prod.mk.eta`, `Set.Nonempty.ne_empty`, `Set.disjoint_iUnion₂_right`, `Set.disjoint_left`, `Set.ext`, `Set.finite_range`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_iUnion₂`, `Set.mem_preimage`, `Set.mem_setOf_eq`, `Set.mem_union`, `Set.not_nonempty_iff_eq_empty`, `Set.union_subset`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `FiniteDimensional.span_of_finite`, `Submodule.mem_span_range_iff_exists_fun`, `Submodule.subset_span`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (102): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.locallyIntegrableOn`, `ENNReal.measurable_ofReal`, `IsOpen.measurableSet`, `IsOpen.measure_pos`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.IntegrableOn.indicator`, `MeasureTheory.IntegrableOn.integrable_indicator`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.LocallyIntegrableOn.sub`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_self`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.MemLp.toLp_const_smul`, `MeasureTheory.MemLp.toLp_eq_toLp_iff`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_pos_iff_support_of_nonneg_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `measurableSet_ball`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (48): `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.of_eq`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.univ_mem'`, `LE.le.lt_or_eq`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_Ioo`, `Set.mem_iUnion`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne'`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `min_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `tendsto_natCast_atTop_atTop`, `top_le_iff`
- Mathlib.Topology (117): `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.eventually_ne`, `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.smul_apply`, `ContinuousMap.continuous`, `ENNReal.tendsto_nhds_zero`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.EventuallyEq.eventuallyEq_nhds`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_atTop`, `HasCompactSupport.intro`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `Homeomorph.isOpenMap`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.mem_of_tendsto`, `IsClosed.union`, `IsCompact.exists_isMaxOn`, `IsCompact.of_isClosed_subset`, `IsConnected.isPreconnected`, `IsConnected.nonempty`, `IsOpen.frontier_eq`, `IsOpen.inter`, `IsOpen.inter_closure`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `IsPathConnected.isConnected`, `IsPreconnected.intermediate_value`, `IsPreconnected.subset_left_of_subset_union`, `LipschitzWith.const_max`, `LipschitzWith.const_min`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.id`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_ball'`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.eventually_nhds_iff_ball`, `Metric.isBounded_ball`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closure_iff`, `Metric.mem_nhds_iff`, `Metric.nonempty_ball`, `Prod.dist_eq`, `Real.dist_eq`, `Submodule.closed_of_finiteDimensional`, `TopologicalSpace.isOpen_iUnion_countable`, `closure_minimal`, `closure_mono`, `continuousOn_const`, `continuous_abs`, `continuous_add`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_snd`, `dist_comm`, `dist_triangle`, `frontier_eq_empty_iff`, `frontier_subset_closure`, `ge_of_tendsto'`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `interior_maximal`, `interior_subset`, `isClosed_le`, `isClosed_tsupport`, `isOpen_Ioo`, `isOpen_biUnion`, `isOpen_interior`, `isOpen_lt`, `notMem_tsupport_iff_eventuallyEq`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport.eq_1`

The proof also uses 840 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
