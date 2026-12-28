---
note: "Backward-Characteristic-Rate-One-Dimension"
lean_digest: "sha256:ec2c107158c1d3860767b21181202f170ad5e8fc78352f556e840937837f335e"
---

<!-- generated:start -->
# Proof of In one dimension backward characteristics have average velocity within 1/|t| of Hbar'(p)

The record of the Lean proof of [[Backward-Characteristic-Rate-One-Dimension]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.backwardCharacteristic_rate_one_dim`, in `PDEBase.HamiltonJacobi.OptimalRate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Backward-Characteristic]]
- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Tonelli-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Calibrated-Curve]]
- [[Cauchy-Value-Function]]
- [[Lagrangian-Gradients]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Lax-Oleinik-Semigroup]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Integrable]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Superlinear-Growth]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Effective-Hamiltonian-Characterization]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Legendre-Transform-Duality]]
- [[Action-Inequality-Lipschitz-Curves]]
- [[Backward-Characteristic-Differentiability]]
- [[Lax-Oleinik-Cell-Solution]]
- [[Periodic-Action-Minimizer-Regularity]]
- [[Backward-Characteristics]]
- [[Effective-Hamiltonian-Convex]]
- [[Effective-Hamiltonian-Inf-Max]]
- [[Effective-Hamiltonian-Properties]]
- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Periodic-Integral-Mean-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (144): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Finset.sum_singleton`, `Function.Periodic.int_mul`, `Function.Periodic.sub_eq`, `Function.Periodic.sub_int_mul_eq`, `Int.ceil_lt_add_one`, `Int.fract.eq_1`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `LinearMap.ker_eq_bot`, `LinearMap.ker_eq_bot'`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_le`, `abs_lt`, `abs_mul`, `abs_mul_abs_self`, `abs_neg`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_pos`, `abs_sub_comm`, `abs_zero`, `add_apply`, `add_comm`, `add_eq_left`, `add_neg_cancel`, `add_neg_cancel_right`, `add_nonneg`, `add_pos'`, `add_pos_of_pos_of_nonneg`, `add_smul`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `discrim_le_zero`, `div_le_div_iff₀`, `div_le_iff₀`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_neg`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `exists_nat_gt`, `injective_iff_map_eq_zero`, `inv_anti₀`, `inv_inj`, `inv_inv`, `inv_mul_cancel₀`, `inv_mul_eq_div`, `inv_mul_lt_iff₀`, `inv_neg`, `inv_nonneg`, `inv_pos`, `inv_pos_of_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `le_of_mul_le_mul_right`, `lt_abs`, `lt_of_mul_lt_mul_left`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_div_assoc`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_abs_le`, `neg_add_cancel`, `neg_apply`, `neg_eq_zero`, `neg_lt_neg`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_pos`, `neg_smul`, `neg_sub`, `neg_zero`, `one_apply_eq_self`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_lt_pow_left₀`, `pow_one`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_neg`, `smul_smul`, `sq`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (226): `Asymptotics.IsLittleO.def`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.continuousOn_deriv_of_isOpen`, `ContDiffOn.differentiableOn`, `ContDiffOn.exists_lipschitzOnWith`, `ContDiffOn.mono`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `Continuous.inner`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ContinuousOn.norm`, `Convex.image_sub_le_mul_sub_of_deriv_le`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `Convex.mul_sub_le_image_sub_of_le_deriv`, `Convex.prod`, `ConvexOn.comp_linearMap`, `ConvexOn.deriv_le_slope`, `ConvexOn.le_max_of_mem_Icc`, `ConvexOn.subset`, `Differentiable.comp`, `Differentiable.const_mul`, `Differentiable.continuous`, `Differentiable.differentiableOn`, `Differentiable.prodMk`, `Differentiable.sub`, `DifferentiableAt.clm_apply`, `DifferentiableAt.comp`, `DifferentiableAt.derivWithin`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `DifferentiableWithinAt.differentiableAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `EuclideanSpace.inner_single_left`, `EuclideanSpace.inner_single_right`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.add`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.comp_add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.hasFDerivAt`, `HasDerivAt.inner`, `HasDerivAt.neg`, `HasDerivAt.of_local_left_inverse`, `HasDerivAt.pow`, `HasDerivAt.prodMk`, `HasDerivAt.scomp`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasDerivAt.unique`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.congr_deriv`, `HasDerivWithinAt.derivWithin`, `HasDerivWithinAt.hasDerivAt`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.neg`, `HasDerivWithinAt.prodMk`, `HasDerivWithinAt.scomp`, `HasDerivWithinAt.union`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.inner`, `HasFDerivAt.isLittleO`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `HasGradientAt.differentiableAt`, `HasGradientAt.gradient`, `HasStrictDerivAt.hasDerivAt`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `IsSymmSndFDerivAt.eq`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `ODE_solution_unique_of_mem_Icc_left`, `PiLp.continuous_ofLp`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `PiLp.norm_single`, `PiLp.proj_apply`, `PiLp.single_apply`, `PiLp.single_eq_same`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.norm_of_nonpos`, `Real.sq_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq_eq_abs`, `Real.sqrt_zero`, `Real.tendsto_log_atTop`, `antitoneOn_of_deriv_nonpos`, `coe_nnnorm`, `constant_of_has_deriv_right_zero`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_one_iff_deriv`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `contDiff_succ_iff_fderiv`, `continuous_norm`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_Ici`, `convex_Iic`, `convex_Ioi`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `deriv_add_const`, `deriv_add_const'`, `deriv_comp_add_const`, `deriv_comp_neg`, `differentiableAt_const`, `differentiableAt_id`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_le_norm_add_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `exists_hasDerivAt_eq_slope`, `fderiv_clm_apply`, `fderiv_comp_add_right`, `fderiv_fun_const`, `fderiv_sub_const`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasDerivWithinAt_Ioi_iff_Ici`, `hasDerivWithinAt_id`, `hasDerivWithinAt_iff_tendsto_slope`, `hasDerivWithinAt_univ`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `hasGradientAt_iff_hasFDerivAt`, `inner_add_left`, `inner_gradient_left`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `integral_inv_of_pos`, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `isBounded_iff_forall_norm_le`, `is_const_of_deriv_eq_zero`, `lipschitzWith_of_nnnorm_fderiv_le`, `minSmoothness_of_isRCLikeNormedField`, `monotoneOn_of_deriv_nonneg`, `norm_eq_zero`, `norm_inv`, `norm_le_norm_add_norm_sub'`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_sub_norm_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`, `strictMonoOn_of_deriv_pos`, `strictMono_of_deriv_pos`, `uniqueDiffOn_Icc`, `uniqueDiffOn_Iic`
- Mathlib.Basic (8): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`
- Mathlib.Data (17): `Finset.univ_unique`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_add`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.ext`, `Set.mem_image_of_mem`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.injective_iff_surjective`, `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (53): `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.integral_hasStrictDerivAt`, `Continuous.intervalIntegrable`, `Continuous.stronglyMeasurableAtFilter`, `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `ContinuousOn.stronglyMeasurableAtFilter`, `Function.Periodic.intervalIntegral_add_eq`, `IntervalIntegrable.add`, `IntervalIntegrable.congr`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.congr_uIoo`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.sub`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `Set.Countable.ae_notMem`, `integrableOn_Icc_iff_integrableOn_Ioc`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.continuousOn_primitive_interval`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_mul_deriv`, `intervalIntegral.integral_comp_neg`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, `intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le`, `intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.intervalIntegral_pos_of_pos_on`, `measurableSet_Icc`, `measurableSet_uIoc`
- Mathlib.Order (88): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.const_mul_atTop`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.Tendsto.mono_left`, `Filter.eventually_atBot`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_of_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_atTop_add_const_left`, `Filter.tendsto_atTop_mono'`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Icc_self`, `Set.Icc_subset_Icc`, `Set.Icc_subset_Iic_self`, `Set.Iic_union_Ici`, `Set.Iio_subset_Iic_self`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.left_mem_Icc`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.mem_uIcc`, `Set.nonempty_Icc`, `Set.right_mem_Icc`, `Set.sdiff_singleton_eq_self`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `Set.uIoo_of_le`, `StrictMono.injective`, `StrictMonoOn.injOn`, `StrictMonoOn.monotoneOn`, `ciInf_le`, `ciSup_le`, `csInf_le`, `exists_lt_of_ciInf_lt`, `iSup_congr`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `lt_trans`, `lt_trichotomy`, `max_eq_left`, `max_lt_iff`, `max_self`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`, `sup_of_le_right`
- Mathlib.Topology (106): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.inv₀`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.comp`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eq_1`, `ContinuousAt.eventually_lt`, `ContinuousAt.fst`, `ContinuousAt.prodMk`, `ContinuousAt.snd`, `ContinuousAt.sup`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.inv₀`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.neg`, `ContinuousOn.pow`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `Filter.Tendsto.neg`, `Iic_mem_nhds`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `Ioo_mem_nhds`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsPreconnected.Icc_subset`, `IsPreconnected.image`, `LipschitzOnWith.dist_le_mul`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.mem_closedBall_self`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuousOn.mono`, `continuousAt_const`, `continuousAt_id`, `continuousAt_id'`, `continuousAt_snd`, `continuousOn_const`, `continuousOn_fst`, `continuousOn_id`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_self`, `dist_sub_right`, `interior_Ici'`, `interior_Iic'`, `interior_Ioi`, `intermediate_value_Icc`, `intermediate_value_Icc'`, `isCompact_univ_pi`, `isOpen_Iio`, `isOpen_Ioi`, `isOpen_lt`, `isOpen_univ`, `isPreconnected_Iio`, `le_of_tendsto`, `mem_nhdsGT_iff_exists_Ioo_subset`, `mem_nhdsWithin_iff_exists_mem_nhds_inter`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `tendsto_const_nhds`, `tendsto_inv_nhdsGT_zero`, `tendsto_nhdsWithin_iff`, `tendsto_nhds_unique`, `tendsto_order`, `tendsto_sub_nhds_zero_iff`

The proof also uses 844 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
