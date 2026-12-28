---
note: "Projected-Mather-Subset-Aubry"
lean_digest: "sha256:9f681cf0464452aeb5f6112d1d104b4d7191be2879a9b76d34342079e83dac6f"
---

<!-- generated:start -->
# Proof of The projected Mather set lies in the projected Aubry set

The record of the Lean proof of [[Projected-Mather-Subset-Aubry]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.projectedMatherSet_subset_projectedAubrySet`, in `PDEBase.Control.MatherMeasures`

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
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Phase-Space]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Flow-Invariant-Measure]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Lagrangian]]
- [[Mather-Measure]]
- [[Mather-Set]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Projected-Mather-Set]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Admissible-Subsolution-Levels]]
- [[Cauchy-Value-Function]]
- [[Coercive-Static-Hamiltonian]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Free-Time-Action-Values]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Lax-Oleinik-Semigroup]]
- [[Loop-Action-Values]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Convolution]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Projected-Aubry-Set-By-Loops]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Periodic-Action-Minimizer-Regularity]]
- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Lipschitz-Weak-Gradient]]
- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Legendre-Transform-Duality]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Inf-Sup]]
- [[Lax-Oleinik-Cell-Solution]]
- [[Backward-Characteristics]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Projected-Aubry-Set-Loop-Characterization]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Action-Minimizer-Speed-Bound]]
- [[Euler-Lagrange-Flow-Continuous]]
- [[Euler-Lagrange-Flow-Group-Law]]
- [[Euler-Lagrange-Flow-Periodic]]
- [[Static-Viscosity-Supersolution-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (114): `AddSubgroup.mem_zmultiples_iff`, `CharP.cast_eq_zero`, `Equiv.subRight_apply`, `Even.pow_nonneg`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Int.one_le_abs`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_assoc`, `add_comm`, `add_le_add`, `add_mul`, `add_neg_cancel`, `add_neg_cancel_right`, `add_nonneg`, `add_pos'`, `add_right_comm`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_eq_mul_one_div`, `div_le_div_of_nonneg_right`, `div_one`, `div_pos`, `even_two_mul`, `half_lt_self`, `half_pos`, `injective_iff_map_eq_zero`, `inv_mul_eq_div`, `inv_mul_le_iff₀`, `inv_pos`, `inv_pos_of_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_add_cancel`, `neg_add_cancel_right`, `neg_add_rev`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_smul`, `smul_zero`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (175): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.support_normed_eq`, `ContDiffBump.zero_of_le_dist`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.continuous₂`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `ConvexOn.continuousOn`, `ConvexOn.deriv_le_slope`, `ConvexOn.map_integral_le`, `ConvexOn.map_sum_le`, `Differentiable.const_mul`, `Differentiable.differentiableAt`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.prodMk`, `HasDerivAt.scomp`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.prodMk`, `HasDerivWithinAt.scomp`, `HasFDerivAt.add_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sum`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `HasGradientAt.gradient`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `LipschitzWith.ae_differentiableAt`, `MeasureTheory.convolution_def`, `ODE_solution_unique_of_mem_Icc_left`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `continuous_norm`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `deriv_comp_add_const`, `differentiableAt_comp_add_right`, `differentiableAt_euclidean`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_self_sub_left`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `fderiv_add_const`, `fderiv_comp_add_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_gradient_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `is_const_of_deriv_eq_zero`, `lipschitzWith_of_nnnorm_fderiv_le`, `mem_ball_zero_iff`, `norm_add_le`, `norm_eq_zero`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `tendsto_zero_iff_norm_tendsto_zero`, `toDual_gradient`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Iic`
- Mathlib.Basic (15): `ENNReal.coe_zero`, `ENNReal.inv_mul_cancel`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.toNNReal_zero`, `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (38): `Finset.Nonempty.card_pos`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.not_nonempty_iff_eq_empty`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_succ`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.eq_empty_iff_forall_notMem`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_of_empty`, `Set.iUnion_subset_iff`, `Set.image_congr`, `Set.image_mono`, `Set.inter_subset_left`, `Set.mem_compl_iff`, `Set.mem_empty_iff_false`, `Set.mem_iUnion₂`, `Set.mem_image`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.not_nonempty_iff_eq_empty`, `Set.prod_mono`, `Subtype.prop`, `zsmul_eq_mul`
- Mathlib.Dynamics (3): `MeasureTheory.Conservative.ae_frequently_mem_of_mem_nhds`, `MeasureTheory.MeasurePreserving.conservative`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (2): `QuotientAddGroup.eq`, `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (2): `Equiv.injective`, `Function.iterate_succ_apply'`
- Mathlib.MeasureTheory (132): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.ae_differentiableAt`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `Continuous.stronglyMeasurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.congr`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `IsClosed.measurableSet`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzWith.comp_absolutelyContinuousOnInterval`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.norm`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.measure_compl_support`, `MeasureTheory.Measure.mem_support_iff_forall`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.MeasurePreserving.integrable_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.integral_prod_right'`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_smul_measure`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_union_null`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_const`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `Real.volume_Ioc`, `Real.volume_real_Ioc_of_le`, `Set.Countable.ae_notMem`, `integrableOn_Icc_iff_integrableOn_Ioc`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegrable_iff`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousAt_of_dominated_interval`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_ae_restrict`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`, `measurableSet_Icc`, `measurableSet_Ioo`, `measurableSet_uIoc`
- Mathlib.Order (83): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEqSet.symm`, `Filter.Frequently.and_eventually`, `Filter.Frequently.exists`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_all_finset`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_of_mem`, `Filter.eventually_smallSets`, `Filter.mem_inf_of_right`, `Filter.mem_map`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.tendsto_inf_left`, `Filter.tendsto_map'_iff`, `Filter.tendsto_principal`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Iic_self`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.compl_inter`, `Set.mem_Iic`, `Set.mem_Ioc`, `Set.mem_iUnion`, `Set.right_mem_uIcc`, `Set.uIcc_of_le`, `Set.uIcc_subset_uIcc`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `bot_le`, `ciSup_le`, `csInf_le`, `csSup_le`, `csSup_singleton`, `eq_or_lt_of_le`, `inf_le_right`, `le_antisymm`, `le_ciSup`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_right`, `min_le_left`, `min_le_right`, `monotone_const`, `ne_of_gt`, `not_le`, `not_le_of_gt`, `not_lt`, `subset_rfl`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (159): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.comp_continuousOn`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.pow`, `ContinuousOn.prodMk`, `Equiv.tsum_eq`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.div_atTop`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `Homeomorph.isOpenQuotientMap`, `Icc_mem_nhds`, `Iic_mem_nhds`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.preimage`, `IsCompact.elim_nhds_subcover`, `IsCompact.exists_clusterPt`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.inter_left`, `IsCompact.isBounded`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `IsOpen.prod`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.id`, `IsOpenQuotientMap.isQuotientMap`, `IsOpenQuotientMap.piMap`, `IsOpenQuotientMap.prodMap`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_mem_nhds`, `Metric.closure_ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `QuotientAddGroup.isOpenQuotientMap_mk`, `Real.dist_eq`, `TendstoUniformly.tendstoLocallyUniformly`, `Topology.IsQuotientMap.continuous_iff`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.sub`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `closure_minimal`, `continuousOn_const`, `continuousOn_univ`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`, `continuous_sub_right`, `dist_add_right`, `dist_comm`, `dist_nonneg`, `dist_pos`, `dist_self`, `dist_sub_right`, `dist_triangle`, `eventually_nhdsWithin_iff`, `ge_of_tendsto'`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `isClosed_eq`, `isClosed_tsupport`, `isClosed_univ`, `isCompact_sphere`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_iff_mem_nhds`, `isOpen_lt`, `isOpen_univ`, `isSeqClosed_iff_isClosed`, `le_of_tendsto_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `mem_closure_iff`, `mem_nhdsWithin_iff_exists_mem_nhds_inter`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `prod_mem_nhds`, `squeeze_zero`, `subset_closure`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`, `tsum_congr`, `tsum_eq_single`, `tsum_nonneg`, `tsum_zero`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_id`
- TauCeti.MeasureTheory (1): `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'`

The proof also uses 955 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
