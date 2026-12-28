---
note: "BD-Kernel-Rigid-Displacements"
lean_digest: "sha256:5d1a99dd29c88e8785bd0bb07f0c14d5e0a90b5657ca354b247e5b113bf70137"
---

<!-- generated:start -->
# Proof of The kernel of the symmetric gradient

The record of the Lean proof of [[BD-Kernel-Rigid-Displacements]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.eq_rigid_of_deformationVariation_eq_zero`, in `AnalysisBase.BoundedVariation.DeformationStructure`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]
- [[Rigid-Displacement]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Convolution]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (80): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_eq_single`, `Finset.sum_ite_eq'`, `Finset.sum_ite_irrel`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Pi.sub_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_mul`, `abs_nonneg`, `abs_of_pos`, `add_apply`, `add_assoc`, `add_comm`, `add_le_add`, `add_left_cancel`, `add_lt_add_of_lt_of_le`, `add_sub_cancel_left`, `add_zero`, `conj_trivial`, `div_le_div₀`, `div_le_iff₀`, `div_lt_div_iff₀`, `div_lt_div_of_pos_right`, `div_mul_eq_mul_div`, `div_one`, `div_pos`, `div_self`, `exists_nat_one_div_lt`, `half_le_self`, `half_pos`, `ite_pow`, `map_add`, `mul_add`, `mul_assoc`, `mul_ite`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_add_cancel_right`, `neg_apply`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `nonpos_iff_eq_zero`, `one_div_nonneg`, `one_lt_two`, `one_mul`, `one_ne_zero`, `one_pow`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_right_injective`, `sq_abs`, `sq_nonneg`, `sub_apply`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_self`, `two_mul`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_pow`
- Mathlib.Analysis (76): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffBump.contDiff_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.differentiable`, `ContinuousLinearMap.fderiv`, `ContinuousLinearMap.le_opNorm`, `Convex.isPreconnected`, `Differentiable.differentiableOn`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `EuclideanSpace.basisFun_apply`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.continuous_convolution_left`, `HasCompactSupport.convolutionExists_left`, `HasCompactSupport.fderiv_apply`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `IsOpen.is_const_of_fderiv_eq_zero`, `MeasureTheory.Integrable.convolution_integrand`, `MeasureTheory.convolution_congr`, `MeasureTheory.convolution_def`, `MeasureTheory.convolution_lsmul`, `OrthonormalBasis.sum_repr`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.proj_apply`, `PiLp.single_apply`, `Real.enorm_of_nonneg`, `contDiff_const`, `contDiff_id`, `convex_ball`, `differentiableAt_const`, `dist_eq_norm`, `dist_zero_right`, `enorm_mul`, `fderiv_clm_apply`, `fderiv_comp_add_right`, `fderiv_const_mul`, `fderiv_fun_add`, `fderiv_fun_const`, `fderiv_fun_neg`, `fderiv_fun_sub`, `inner_add_left`, `inner_add_right`, `inner_smul_left`, `inner_smul_right`, `inner_zero_left`, `inner_zero_right`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `minSmoothness_of_isRCLikeNormedField`, `norm_add_le`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_sum_le`, `ofReal_norm`
- Mathlib.Basic (13): `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_one`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `ite_and`
- Mathlib.Data (8): `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Nat.mono_cast`, `Set.disjoint_left`, `Set.inter_subset_left`, `Set.inter_subset_right`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Module.Basis.ext`
- Mathlib.Logic (1): `Function.sometimes_spec`
- Mathlib.MeasureTheory (86): `AEMeasurable.restrict`, `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `Continuous.compMeasurePreservingLp`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `ENNReal.measurable_ofReal`, `IsOpen.measurableSet`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.const_add`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.locallyIntegrable`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_compMeasurePreserving`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Measure.eqOn_open_of_ae_eq`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.locallyIntegrable`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_biUnion_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integrable_of_integral_eq_one`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_right_eq_self`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_eq_zero_of_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_finsetSum'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_sub_right`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.setLIntegral_mono'`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (35): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.filter_mono`, `Filter.EventuallyEq.of_eq`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_nat`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `bot_le`, `le_antisymm`, `le_iSup`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (56): `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.comp`, `Continuous.const_add`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.tendsto`, `ContinuousLinearMap.coe_injective`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousMap.continuous`, `ENNReal.tendsto_nhds_zero`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mul_left`, `HasCompactSupport.neg`, `HasCompactSupport.of_support_subset_isCompact`, `IsClosed.mem_of_tendsto`, `IsCompact.of_isClosed_subset`, `IsConnected.isPreconnected`, `IsConnected.nonempty`, `IsOpen.inter`, `IsOpen.mem_nhds`, `IsPreconnected.subset_left_of_subset_union`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_nhds_iff`, `Submodule.closed_of_finiteDimensional`, `TopologicalSpace.countable_cover_nhdsWithin`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `gt_mem_nhds`, `isClosed_tsupport`, `isOpen_iff_forall_mem_open`, `mem_nhdsWithin_of_mem_nhds`, `subset_closure`, `subset_tsupport`, `tendsto_const_nhds`, `tendsto_finsetSum`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport.eq_1`, `tsupport_comp_eq_preimage`, `tsupport_mul_subset_right`, `tsupport_neg`

The proof also uses 730 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
