---
note: "Lipschitz-Graph-Theorem"
lean_digest: "sha256:e66260355f31bb0e52203b855dd6604dac11be8a55ae4316864f664f136250c2"
---

<!-- generated:start -->
# Proof of Mather's Lipschitz graph theorem

The record of the Lean proof of [[Lipschitz-Graph-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.lipschitzGraph_projectedMatherSet`, in `PDEBase.Control.MatherMeasures`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Phase-Space]]
- [[Torus-Euler-Lagrange-Flow]]
- [[Flow-Invariant-Measure]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Torus-Lagrangian]]
- [[Mather-Measure]]
- [[Mather-Set]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Mather-Set]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Calibrated-Curve]]
- [[Cauchy-Value-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Lax-Oleinik-Semigroup]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Measure-Prod]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Periodic-Action-Minimizer-Regularity]]
- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Legendre-Transform-Duality]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Calibrated-Curve-Differentiability]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Lax-Oleinik-Cell-Solution]]
- [[Backward-Characteristics]]
- [[Action-Minimizer-Speed-Bound]]
- [[Effective-Hamiltonian-Characterization]]
- [[Euler-Lagrange-Flow-Continuous]]
- [[Euler-Lagrange-Flow-Group-Law]]
- [[Euler-Lagrange-Flow-Periodic]]
- [[Static-Viscosity-Solution-Consistency]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (96): `AddSubgroup.mem_zmultiples_iff`, `Even.pow_nonneg`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_one`, `abs_sub`, `add_comm`, `add_le_add`, `add_neg_cancel`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `injective_iff_map_eq_zero`, `inv_mul_eq_div`, `inv_pos`, `inv_pos_of_pos`, `le_abs_self`, `le_div_iff₀`, `le_of_mul_le_mul_left`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_lt_mul_of_pos_left`, `mul_max_of_nonneg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_sub`, `neg_add_cancel`, `neg_add_cancel_right`, `neg_add_rev`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `pow_pos`, `smul_eq_mul`, `smul_zero`, `sq`, `sq_le_sq'`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_sub`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (155): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `Convex.prod`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.mul`, `HasDerivAt.prodMk`, `HasDerivAt.scomp`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_simp`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.prodMk`, `HasDerivWithinAt.scomp`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `ODE_solution_unique_of_mem_Icc_left`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Prod.norm_def`, `Real.le_sqrt_of_sq_le`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sqrt_nonneg`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `continuous_norm`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_closedBall`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `deriv_comp_add_const`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `fderiv_comp_add_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_add_left`, `inner_gradient_left`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `integral_id`, `is_const_of_deriv_eq_zero`, `lipschitzWith_of_nnnorm_fderiv_le`, `norm_add_le`, `norm_eq_zero`, `norm_fderiv_le_of_lipschitz`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_zero_iff_norm_tendsto_zero`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Iic`
- Mathlib.Basic (13): `ENNReal.coe_zero`, `ENNReal.inv_mul_cancel`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.toNNReal_zero`, `ENNReal.toReal_inv`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`
- Mathlib.Data (18): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.ext`, `Set.iUnion_subset_iff`, `Set.mem_compl_iff`, `Set.mem_empty_iff_false`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.mem_univ`, `Set.prod_mono`, `Subtype.prop`, `zsmul_eq_mul`
- Mathlib.GroupTheory (1): `QuotientAddGroup.eq`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (89): `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Continuous.stronglyMeasurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.add`, `IntervalIntegrable.congr`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `IntervalIntegrable.trans`, `IsClosed.measurableSet`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.norm`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Measure.isProbabilityMeasure_map_iff`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.mem_support_iff_forall`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.MeasurePreserving.integrable_comp`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure`, `MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.integral_prod_right'`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_prod_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_eq_zero_iff_of_nonneg_ae`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_smul_measure`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_empty`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.setIntegral_const`, `Real.volume_Ioc`, `Real.volume_real_Ioc_of_le`, `Set.Countable.ae_notMem`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.abs_integral_le_integral_abs`, `intervalIntegral.continuousAt_of_dominated_interval`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le`, `measurableSet_Icc`, `measurableSet_uIoc`
- Mathlib.Order (62): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_of_mem`, `Filter.mem_inf_of_right`, `Filter.mem_map`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.tendsto_inf_left`, `Filter.tendsto_map'_iff`, `Filter.tendsto_principal`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Iic_self`, `Set.Ioc_subset_Icc_self`, `Set.mem_Iic`, `Set.mem_Ioc`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `bot_le`, `ciSup_le`, `csInf_le`, `eq_or_lt_of_le`, `inf_le_right`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_right`, `min_le_left`, `min_le_right`, `monotone_const`, `ne_of_gt`, `not_le`, `not_lt`, `tendsto_natCast_atTop_atTop`
- Mathlib.Topology (80): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.ext`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.mono`, `ContinuousOn.pow`, `ContinuousOn.prodMk`, `Filter.Tendsto.atTop_add`, `Filter.Tendsto.div_atTop`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `Homeomorph.isOpenQuotientMap`, `Icc_mem_nhds`, `Iic_mem_nhds`, `IsCompact.exists_clusterPt`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isClosed`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.id`, `IsOpenQuotientMap.isQuotientMap`, `IsOpenQuotientMap.piMap`, `IsOpenQuotientMap.prodMap`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.closedBall_mem_nhds`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `QuotientAddGroup.isOpenQuotientMap_mk`, `Topology.IsQuotientMap.continuous_iff`, `UniformContinuousOn.mono`, `closure_minimal`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`, `dist_comm`, `dist_sub_right`, `isClosed_eq`, `isCompact_univ`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_lt`, `le_of_tendsto_of_tendsto`, `mem_nhdsWithin_iff_exists_mem_nhds_inter`, `nhdsWithin_le_nhds`, `prod_mem_nhds`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_sub_nhds_zero_iff`

The proof also uses 829 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
