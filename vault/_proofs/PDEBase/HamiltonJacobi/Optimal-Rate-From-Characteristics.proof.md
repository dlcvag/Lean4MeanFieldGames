---
note: "Optimal-Rate-From-Characteristics"
lean_digest: "sha256:11d8e0943aafd5cb77aacf17915a0a17876ac2bc5d1a39c3b389623c66f61311"
---

<!-- generated:start -->
# Proof of Optimal upper rate from a uniform rate for backward characteristics

The record of the Lean proof of [[Optimal-Rate-From-Characteristics]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.upper_rate_of_backwardCharacteristic_rate`, in `PDEBase.HamiltonJacobi.OptimalRate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Lagrangian-Of-Hamiltonian]]
- [[Backward-Characteristic]]
- [[Bounded-Lipschitz-On-Strips]]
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
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Hopf-Lax-Function]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Measure-Prod]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Superlinear-Growth]]
- [[Tonelli-Legendre-Hamiltonian]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Properties]]
- [[Hopf-Lax-Minimizer-Exists]]
- [[Hopf-Lax-Viscosity-Solution]]
- [[Periodic-Homogenization-Oscillating-Uniform]]
- [[Periodic-Homogenization-Existence]]
- [[Effective-Hamiltonian-Convex]]
- [[Legendre-Transform-Duality]]
- [[Viscosity-Solution-Consistency]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (119): `Even.pow_nonneg`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Int.ceil_lt_add_one`, `Int.fract_add_floor`, `Int.fract_lt_one`, `Int.fract_nonneg`, `Int.le_ceil`, `LinearMap.ker_eq_bot`, `LinearMap.ker_eq_bot'`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_sub_abs_le_abs_sub`, `abs_sub_comm`, `abs_sub_le`, `abs_sub_round`, `abs_zero`, `add_apply`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_sub_cancel`, `add_sub_cancel_left`, `add_sub_cancel_right`, `add_zero`, `discrim_le_zero`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_le_one`, `div_lt_div_of_pos_right`, `div_lt_iff₀`, `div_neg_of_neg_of_pos`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `exists_nat_gt`, `injective_iff_map_eq_zero`, `inv_mul_cancel₀`, `inv_mul_eq_div`, `inv_mul_le_iff₀`, `inv_nonneg`, `le_abs_self`, `le_div_iff₀`, `le_mul_of_one_le_left`, `le_of_forall_pos_le_add`, `le_of_mul_le_mul_right`, `lt_add_of_pos_right`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_assoc`, `mul_div_assoc'`, `mul_div_cancel₀`, `mul_inv_cancel₀`, `mul_le_mul`, `mul_le_mul_iff_of_pos_left`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_ne_zero`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_div`, `neg_eq_zero`, `neg_le_abs`, `neg_ne_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_nonneg`, `neg_sub`, `neg_zero`, `nsmul_eq_mul`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `pow_pos`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_smul`, `smul_sub`, `smul_zero`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_lt_one`, `zero_lt_one'`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (148): `Bornology.IsBounded.exists_norm_le`, `ContDiff.add`, `ContDiff.clm_comp`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.smul`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.image_mem_toOpenPartialHomeomorph_target`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.to_localInverse`, `ContDiffOn.add`, `ContDiffOn.comp`, `ContDiffOn.const_smul`, `ContDiffOn.continuousOn`, `ContDiffOn.continuousOn_derivWithin`, `ContDiffOn.differentiableOn`, `ContDiffOn.exists_lipschitzOnWith`, `Continuous.clm_comp`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `ConvexOn.continuousOn`, `ConvexOn.deriv_le_slope`, `Differentiable.const_mul`, `Differentiable.differentiableOn`, `Differentiable.sub`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `DifferentiableOn.differentiableAt`, `DifferentiableWithinAt.differentiableAt`, `EuclideanSpace.norm_eq`, `HasDerivAt.add_const`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.const_smul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.div_const`, `HasDerivAt.prodMk`, `HasDerivAt.scomp`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.inner`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `HasFDerivAt.unique`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `IsLocalMin.fderiv_eq_zero`, `IsLocalMin.hasFDerivAt_eq_zero`, `IsSymmSndFDerivAt.eq`, `LinearIsometryEquiv.contDiff`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.isometry`, `LinearIsometryEquiv.norm_map`, `LinearIsometryEquiv.symm_apply_apply`, `LinearIsometryEquiv.symm_apply_eq`, `LipschitzOnWith.ae_differentiableWithinAt_of_mem`, `LipschitzWith.ae_differentiableAt`, `PiLp.continuous_toLp`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.sq_sqrt`, `Real.sqrt_le_iff`, `Real.sqrt_nonneg`, `abs_real_inner_le_norm`, `contDiffOn_const`, `contDiff_const`, `contDiff_fst`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `contDiff_succ_iff_fderiv`, `convexOn_of_deriv2_nonneg'`, `convex_Icc`, `convex_univ`, `deriv.fun_neg`, `derivWithin_of_mem_nhds`, `differentiableAt_const`, `differentiableAt_id`, `differentiable_const`, `differentiable_id`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_fun_const`, `gradient.eq_1`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_id`, `hasFDerivAt_prodMk_left`, `hasFDerivAt_prodMk_right`, `hasFDerivAt_snd`, `inner_add_left`, `inner_gradient_left`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `mem_closedBall_zero_iff`, `minSmoothness_of_isRCLikeNormedField`, `norm_add_le`, `norm_eq_zero`, `norm_fderiv_le_of_lipschitz`, `norm_map`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_right`, `squeeze_zero_norm`, `tendsto_one_div_add_atTop_nhds_zero_nat`, `uniqueDiffOn_Icc`
- Mathlib.Basic (6): `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_max`, `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (16): `Fintype.card_fin`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Prod.mk.eta`, `Set.ext`, `Set.mem_ofPred_eq`, `Set.mem_univ`, `Set.prod_mono`, `Set.subset_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `LinearMap.injective_iff_surjective`, `slope_def_field`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (41): `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `IsOpen.measurableSet`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `Measurable.add`, `Measurable.comp`, `Measurable.prodMk`, `MeasurableSet.compl`, `MeasurableSet.preimage`, `MeasurableSet.prod`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.Measure.ae_ae_comm`, `MeasureTheory.Measure.ae_ne`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_neBot`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.exists_measurable_superset_of_null`, `MeasureTheory.measure_preimage_add`, `Metric.measure_ball_pos`, `Real.volume_Ioo`, `intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'`, `intervalIntegral.integral_add`, `intervalIntegral.integral_comp_div_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_mono_ae_restrict`, `intervalIntegral.integral_same`, `measurableSet_Ioo`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (65): `Eq.ge`, `Eq.le`, `Filter.Eventually.and`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_atTop`, `Filter.eventually_comap`, `Filter.eventually_ge_atTop`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `IsLeast.unique`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.Ioo_subset_Ioi_self`, `Set.mem_Iic`, `Set.mem_Ioi`, `Set.uIcc_of_le`, `Set.uIoc_of_le`, `ciInf_le`, `ciSup_le`, `eq_or_lt_of_le`, `exists_lt_of_ciInf_lt`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_min`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_left`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `subset_rfl`
- Mathlib.Topology (90): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Continuous.const_smul`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.min`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousWithinAt.tendsto`, `Dense.closure_eq`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `Icc_mem_nhds`, `Iic_mem_nhds`, `Ioc_mem_nhdsGT`, `IsClosed.closure_eq`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.congr`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.congr`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Isometry.uniformContinuous`, `LipschitzOnWith.comp`, `LipschitzOnWith.continuousOn`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `Metric.isBounded_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall_self`, `Metric.uniformContinuousOn_iff`, `OpenPartialHomeomorph.right_inv`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.comp`, `UniformContinuous.const_smul`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuousOn_univ`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_add_right`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `gt_mem_nhds`, `isClosed_le`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_univ`, `le_of_tendsto`, `le_of_tendsto_of_tendsto`, `nhdsWithin_le_nhds`, `self_mem_nhdsWithin`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_nhdsWithin_iff`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 807 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
