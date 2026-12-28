---
note: "Mather-Minimization-Closed-Measures"
lean_digest: "sha256:0d7d0a2d1dfedde7858a0da251c64779426be74aea5bc46bf30de430918fd257"
---

<!-- generated:start -->
# Proof of Mañé's relaxed problem over closed measures

The record of the Lean proof of [[Mather-Minimization-Closed-Measures]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.isLeast_integral_closedMeasure`, in `PDEBase.Control.MatherMeasures`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Phase-Space]]
- [[Closed-Measure]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Tonelli-Legendre-Hamiltonian]]
- [[Torus-Lagrangian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Cauchy-Value-Function]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Flow-Invariant-Measure]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Lax-Oleinik-Semigroup]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Convolution]]
- [[Mathlib-Lintegral]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Periodic-Action-Minimizer-Regularity]]
- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Euler-Lagrange-Flow-Continuous]]
- [[Flow-Invariant-Measure-Closed]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Lax-Oleinik-Cell-Solution]]
- [[Backward-Characteristics]]
- [[Legendre-Transform-Duality]]
- [[Lipschitz-Weak-Gradient]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Lipschitz-Subsolution-Characterization]]
- [[Action-Minimizer-Speed-Bound]]
- [[Euler-Lagrange-Flow-Group-Law]]
- [[Euler-Lagrange-Flow-Periodic]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (92): `AddSubgroup.mem_zmultiples_iff`, `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `add_comm`, `add_le_add`, `add_mul`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_smul`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_right_comm`, `add_zero`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `even_two_mul`, `half_pos`, `injective_iff_map_eq_zero`, `inv_mul_eq_div`, `inv_pos`, `inv_pos_of_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_zero`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_add_cancel`, `neg_add_cancel_right`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_add`, `smul_eq_mul`, `smul_zero`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_pos`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (156): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_normed_eq`, `ContDiffBump.zero_of_le_dist`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.continuous₂`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `ConvexOn.continuousOn`, `ConvexOn.deriv_le_slope`, `ConvexOn.map_integral_le`, `Differentiable.const_mul`, `Differentiable.differentiableAt`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.prodMk`, `HasDerivAt.scomp`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.prodMk`, `HasDerivWithinAt.scomp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `MeasureTheory.convolution_def`, `ODE_solution_unique_of_mem_Icc_left`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `continuous_norm`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `deriv_comp_add_const`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `fderiv_comp_add_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_add_left`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `is_const_of_deriv_eq_zero`, `lipschitzWith_of_nnnorm_fderiv_le`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_eq_zero`, `norm_inner_le_norm`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_zero_iff_norm_tendsto_zero`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Iic`
- Mathlib.Basic (13): `ENNReal.coe_zero`, `ENNReal.inv_mul_cancel`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.toNNReal_zero`, `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `ExistsUnique.exists`, `ExistsUnique.unique`, `Real.le_coe_toNNReal`
- Mathlib.Data (18): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `List.TFAE.out`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.ext`, `Set.mem_compl_iff`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_univ`, `Set.prod_mono`, `Subtype.prop`, `zsmul_eq_mul`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `QuotientAddGroup.eq`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (98): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.trans`, `IsClosed.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.inner`, `MeasurableEquiv.measurable`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_smul_measure`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.measure_empty`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `Real.volume_Ioc`, `Set.Countable.ae_notMem`, `integrableOn_Icc_iff_integrableOn_Ioc`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`, `measurableSet_Icc`, `measurable_fst`, `measurable_snd`, `measurable_subtype_coe`
- Mathlib.Order (61): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_of_mem`, `Filter.mem_inf_of_right`, `Filter.mem_map`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.tendsto_inf_left`, `Filter.tendsto_map'_iff`, `Filter.tendsto_principal`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Iic_self`, `Set.Ioc_subset_Icc_self`, `Set.mem_Iic`, `Set.mem_Ioc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `bot_le`, `ciSup_le`, `csInf_le`, `eq_or_lt_of_le`, `inf_le_right`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_right`, `min_le_left`, `min_le_right`, `monotone_const`, `ne_of_gt`, `not_le`, `not_lt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (90): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.pow`, `ContinuousOn.prodMk`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `Homeomorph.isOpenQuotientMap`, `Icc_mem_nhds`, `Iic_mem_nhds`, `IsCompact.exists_clusterPt`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.id`, `IsOpenQuotientMap.isQuotientMap`, `IsOpenQuotientMap.piMap`, `IsOpenQuotientMap.prodMap`, `LipschitzWith.continuous`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `QuotientAddGroup.isOpenQuotientMap_mk`, `Real.dist_eq`, `Topology.IsQuotientMap.continuous_iff`, `UniformContinuousOn.mono`, `continuousOn_const`, `continuousOn_univ`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_lt`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `mem_nhdsWithin_iff_exists_mem_nhds_inter`, `nhdsWithin_le_nhds`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`, `tsupport.eq_1`

The proof also uses 846 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
