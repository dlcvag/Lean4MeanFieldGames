---
note: "Aubry-Calibrated-Line"
lean_digest: "sha256:9de3624fe72a7eae270671df90a13f8cfb8190683b6e60873f83e5b9b987ca3e"
---

<!-- generated:start -->
# Proof of Calibrated curves on $\mathbb{R}$ through points of the projected Aubry set

The record of the Lean proof of [[Aubry-Calibrated-Line]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.exists_calibrated_line_aubry`, in `PDEBase.Control.AubryLagrangian`

## Prerequisites

### Used in the statement

- [[Calibrated-Curve]]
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
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Projected-Aubry-Set]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Periodic-Lagrangian-Action]]
- [[Action-Minimizer]]
- [[Admissible-Subsolution-Levels]]
- [[Cauchy-Value-Function]]
- [[Coercive-Static-Hamiltonian]]
- [[Euler-Lagrange-Curve]]
- [[Euler-Lagrange-Flow]]
- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Free-Time-Action-Values]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Loop-Action-Values]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Projected-Aubry-Set-By-Loops]]
- [[Subdifferential]]
- [[Superlinear-Growth]]

## Theorems used in the proof

- [[Legendre-Transform-Duality]]
- [[Calibrated-Curve-Differentiability]]
- [[Lipschitz-Weak-Gradient]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Euler-Lagrange-Curve-Existence-Uniqueness]]
- [[Euler-Lagrange-Flow-Continuous]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Lagrangian-Inherited-Properties]]
- [[Periodic-Action-Minimizer-Initial-Cost]]
- [[Periodic-Action-Minimizer-Regularity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (107): `CharP.cast_eq_zero`, `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `Int.one_le_abs`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `MonoidWithZeroHom.map_ite_one_zero`, `Nat.le_ceil`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub`, `abs_zero`, `add_assoc`, `add_comm`, `add_mul`, `add_neg_cancel`, `add_neg_cancel_right`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `div_le_div_iff₀`, `div_le_iff₀`, `div_le_one`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `exists_nat_ge`, `half_lt_self`, `half_pos`, `injective_iff_map_eq_zero`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_mul_lt_iff₀`, `inv_pos_of_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_left`, `lt_add_of_pos_right`, `map_add`, `map_neg`, `map_zero`, `mul_comm`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_abs_le`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_smul`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `sub_self`, `sub_smul`, `sub_sub_cancel`, `sub_sub_sub_cancel_right`, `sub_zero`, `two_pos`, `zero_add`, `zero_apply`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (154): `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.differentiableAt`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.to_localInverse`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.differentiableOn`, `ContDiffOn.of_le`, `Continuous.clm_comp`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.continuous₂`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `Convex.prod`, `ConvexOn.continuousOn`, `ConvexOn.deriv_le_slope`, `ConvexOn.map_integral_le`, `Differentiable.const_mul`, `Differentiable.differentiableAt`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableWithinAt.hasDerivWithinAt`, `EuclideanSpace.norm_eq`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.differentiableAt_iff`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.comp_add_const`, `HasDerivAt.comp_sub_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.inner`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivWithinAt.congr`, `HasDerivWithinAt.mono_of_mem_nhdsWithin`, `HasDerivWithinAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_apply`, `MeasureTheory.convolution_def`, `ODE_solution_unique_of_mem_Icc_right`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `UniqueDiffWithinAt.eq_deriv`, `coe_nnnorm`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `convexOn_of_deriv2_nonneg'`, `convex_closedBall`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `derivWithin_univ`, `deriv_add_const`, `deriv_add_const'`, `deriv_comp_add_const`, `differentiableAt_euclidean`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_self_sub_left`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `enorm_ne_top`, `fderiv_comp_add_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_add_left`, `inner_gradient_left`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `is_const_of_deriv_eq_zero`, `mem_ball_zero_iff`, `norm_add_le`, `norm_eq_zero`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pow`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `uniqueDiffWithinAt_Ici`, `uniqueDiffWithinAt_Iic`
- Mathlib.Basic (11): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_le_coe`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (19): `Int.cast_add`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_add`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.countable_singleton`, `Set.ext`, `Set.image_congr`, `Set.mem_image`, `Set.mem_image_of_mem`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (106): `AbsolutelyContinuousOnInterval.add`, `AbsolutelyContinuousOnInterval.ae_differentiableAt`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `ContDiffOn.absolutelyContinuousOnInterval`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ContinuousLinearMap.intervalIntegral_comp_comm`, `ENNReal.measurable_ofReal`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.comp_add_right`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.congr`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.const_mul`, `IntervalIntegrable.div_const`, `IntervalIntegrable.mono_fun'`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IntervalIntegrable.symm`, `IntervalIntegrable.trans`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `LipschitzWith.comp_absolutelyContinuousOnInterval`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.integral_zero`, `MeasureTheory.memLp_two_iff_integrable_sq_norm`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `Set.Countable.ae_notMem`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegrable_iff`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_add_right`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_deriv_eq_sub'`, `intervalIntegral.integral_div`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_ae_restrict`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_symm`, `intervalIntegral.integral_zero`, `intervalIntegral.norm_integral_le_integral_norm`, `measurableSet_Ioc`, `measurableSet_Ioo`, `measurableSet_uIoc`
- Mathlib.Order (63): `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEqSet.symm`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.mono_left`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `IsGLB.exists_between`, `LE.le.eq_or_lt`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `Set.Icc_subset_Icc`, `Set.Ioo_subset_Icc_self`, `Set.mem_Ici`, `Set.mem_Iic`, `Set.right_mem_uIcc`, `Set.uIcc_of_le`, `Set.uIcc_subset_uIcc`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `StrictMono.id_le`, `StrictMono.tendsto_atTop`, `ciSup_le`, `csInf_le`, `csSup_le`, `csSup_singleton`, `le_antisymm`, `le_ciSup`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `subset_rfl`
- Mathlib.Topology (104): `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_add`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `Continuous.uncurry_right`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.prodMk`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.add_const`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.dist`, `Filter.Tendsto.mul`, `Filter.Tendsto.prodMk_nhds`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `Icc_mem_nhds`, `Icc_mem_nhdsGE_of_mem`, `Iio_mem_nhds`, `Ioo_mem_nhdsGT`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Isometry.of_dist_eq`, `LipschitzWith.const`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.lipschitzOnWith`, `LipschitzWith.of_dist_le_mul`, `Metric.ball_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.infDist_image`, `Metric.infDist_lt_iff`, `Metric.infDist_nonneg`, `Metric.infDist_zero_of_mem`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Metric.lipschitz_infDist_pt`, `Metric.mem_ball`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.sub`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `continuousOn_univ`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_add_right`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `eventually_mem_nhdsWithin`, `ge_of_tendsto'`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_le_nhds`, `nhdsWithin_univ`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_sub_nhds_zero_iff`, `tendsto_subseq_of_bounded`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_id`
- TauCeti.MeasureTheory (1): `IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'`

The proof also uses 804 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
