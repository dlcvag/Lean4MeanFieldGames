---
note: "AG-Kernel-Lemma"
lean_digest: "sha256:d8572c56c3c101cc8f1908331d58898df9cc9be004aa14cf98ef3457840860ad"
---

<!-- generated:start -->
# Proof of The distributional kernel of TD$^2$ (Lemma 4.1)

The record of the Lean proof of [[AG-Kernel-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.eq_kernelPoly_of_TD2VanishesOn_loc`, in `Papers.AshrafyanGomes2026.KernelLemma`

## Prerequisites

### Used in the statement

- [[AG-Kernel-Polynomial]]
- [[AG-Partial-Derivatives]]
- [[AG-Test-Function]]
- [[Mathlib-Integral]]
- [[AG-TD2-Vanishes]]

### Used only in the proof

- [[Notation]]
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

- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (43): `Fin.sum_univ_four`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Submodule.add_mem`, `Submodule.smul_mem`, `add_le_add`, `add_lt_add_of_le_of_lt`, `add_zero`, `div_le_div₀`, `div_lt_div_iff₀`, `div_lt_div_of_pos_right`, `div_pos`, `div_self`, `exists_nat_one_div_lt`, `half_le_self`, `half_pos`, `map_add`, `mul_comm`, `mul_le_mul'`, `mul_one`, `mul_one_div`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `one_div_nonneg`, `one_lt_two`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_eq_mul`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le`, `zero_lt_one`
- Mathlib.Analysis (82): `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.precompR_apply`, `Convex.isPreconnected`, `Differentiable.add_const`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.fst`, `Differentiable.fun_add`, `Differentiable.fun_pow`, `Differentiable.snd`, `Differentiable.sub`, `DifferentiableAt.add_const`, `DifferentiableAt.const_mul`, `DifferentiableAt.fst`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.snd`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.contDiff_convolution_right`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.convolutionExists_right`, `HasCompactSupport.fderiv`, `HasCompactSupport.fderiv_apply`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.pow`, `HasDerivAt.prodMk`, `HasDerivAt.unique`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_sub`, `HasFDerivAt.fderiv`, `IsOpen.exists_eq_add_of_fderiv_eq`, `IsOpen.exists_is_const_of_fderiv_eq_zero`, `MeasureTheory.ConvolutionExistsAt.integrable`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.convolution_eq_swap`, `MeasureTheory.convolution_lsmul`, `Real.enorm_of_nonneg`, `contDiff_const`, `contDiff_id`, `contDiff_infty_iff_fderiv`, `convex_ball`, `differentiableAt_const`, `differentiableAt_id`, `differentiable_id`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `fderiv_clm_apply`, `fderiv_fun_const`, `fderiv_fun_neg`, `fderiv_fun_sub`, `fderiv_zero`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`, `norm_neg`, `norm_sub_rev`
- Mathlib.Basic (10): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_one`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`
- Mathlib.Data (10): `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`, `Prod.mk.eta`, `Set.disjoint_iUnion₂_right`, `Set.disjoint_left`, `Set.finite_range`, `Set.mem_iUnion₂`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `FiniteDimensional.span_of_finite`, `Submodule.mem_span_range_iff_exists_fun`, `Submodule.subset_span`
- Mathlib.MeasureTheory (73): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousOn.integrableOn_compact`, `ENNReal.measurable_ofReal`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.IntegrableOn.integrable_indicator`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.MemLp.toLp_const_smul`, `MeasureTheory.MemLp.toLp_eq_toLp_iff`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_sub`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero`, `measurableSet_ball`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (30): `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.of_eq`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (61): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.add_const`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`, `ContinuousMap.continuous`, `ENNReal.tendsto_nhds_zero`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.EventuallyEq.eventuallyEq_nhds`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `IsClosed.mem_of_tendsto`, `IsCompact.of_isClosed_subset`, `IsConnected.isPreconnected`, `IsConnected.nonempty`, `IsOpen.mem_nhds`, `IsPreconnected.subset_left_of_subset_union`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_ball'`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_nhds_iff`, `Submodule.closed_of_finiteDimensional`, `TopologicalSpace.isOpen_iUnion_countable`, `closure_minimal`, `continuous_add`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_snd`, `dist_triangle`, `gt_mem_nhds`, `isClosed_tsupport`, `isOpen_biUnion`, `notMem_tsupport_iff_eventuallyEq`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport.eq_1`

The proof also uses 576 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
