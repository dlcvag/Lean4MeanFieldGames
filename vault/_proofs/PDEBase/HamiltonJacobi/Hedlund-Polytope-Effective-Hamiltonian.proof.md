---
note: "Hedlund-Polytope-Effective-Hamiltonian"
lean_digest: "sha256:7556cc88e371dca4399932246b70322ab1a0dc03eb346cf7dc8f0949fcde896b"
---

<!-- generated:start -->
# Proof of Every centrally symmetric rational polytope is the support set of an effective Hamiltonian |p|/a(y)

The record of the Lean proof of [[Hedlund-Polytope-Effective-Hamiltonian]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_smooth_periodic_effectiveHamiltonian_polytope`, in `PDEBase.HamiltonJacobi.HedlundPolytope`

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
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lipschitz-Weak-Gradient]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Cell-Problem-Existence]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Inf-Sup]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (127): `Finset.abs_sum_le_sum_abs`, `Finset.dvd_prod_of_mem`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_pos`, `Finset.single_le_sum`, `Finset.smul_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_div`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Finset.sum_sub_distrib`, `Int.abs_lt_one_iff`, `Int.cast_mul`, `Int.cast_sum`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Module.Dual.exists_forall_ne_zero_of_forall_exists`, `MonoidWithZeroHom.map_ite_one_zero`, `Nat.cast_prod`, `Rat.den_mul_eq_num`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_div`, `abs_le`, `abs_mul`, `abs_mul_abs_self`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos`, `add_comm`, `add_le_add`, `add_mul`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_smul`, `add_sub_cancel_left`, `add_sub_right_comm`, `add_zero`, `div_eq_inv_mul`, `div_le_div_iff_of_pos_right`, `div_le_div_of_nonneg_right`, `div_le_iff₀`, `div_lt_one`, `div_mul_eq_mul_div`, `div_nonneg`, `div_nonpos_of_nonpos_of_nonneg`, `div_one`, `div_pos`, `eq_div_iff`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `ite_mul`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_sum`, `map_zero`, `mul_comm`, `mul_inv_cancel₀`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_ne_zero`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_right_cancel₀`, `mul_sub`, `neg_abs_le`, `neg_apply`, `neg_eq_zero`, `neg_mul`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `nonneg_of_mul_nonneg_left`, `nsmul_eq_mul`, `one_div`, `one_div_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `one_pow`, `one_smul`, `pow_pos`, `smul_add`, `smul_eq_mul`, `smul_smul`, `sq`, `sq_nonneg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_ne_zero`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_smul`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_le_one`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (118): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.inner`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiff.sum`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `Continuous.inner`, `Continuous.norm`, `ContinuousLinearMap.continuous₂`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousLinearMap.le_opNorm`, `Convex.norm_image_sub_le_of_norm_hasDerivWithin_le`, `ConvexOn.continuousOn`, `ConvexOn.map_integral_le`, `ConvexOn.smul`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasDerivAt.add`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.mul`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasFDerivAt.sum`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.symm_apply_eq`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.norm_single`, `PiLp.single_apply`, `Real.abs_cos_le_one`, `Real.abs_sin_le_one`, `Real.contDiff_cos`, `Real.contDiff_sin`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_sub`, `Real.cos_zero`, `Real.hasDerivAt_sin`, `Real.neg_one_le_cos`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.sin_add_int_mul_two_pi`, `Real.sin_sq_add_cos_sq`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `Submodule.convex`, `WithLp.ofLp_sum`, `contDiff_const`, `contDiff_id`, `convexHull_min`, `convexOn_univ_norm`, `convex_halfSpace_le`, `convex_univ`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_comp_add_right`, `gradient.eq_1`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_add_left`, `inner_add_right`, `inner_neg_right`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_smul_right`, `inner_sub_right`, `inner_zero_left`, `inner_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_inner_le_norm`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sum_le`, `norm_zero`, `real_inner_self_eq_norm_sq`, `subset_convexHull`
- Mathlib.Basic (3): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`
- Mathlib.Data (30): `Finite.exists_min`, `Finset.mem_filter`, `Finset.mem_univ`, `Fintype.card_fin`, `Fintype.card_pos`, `Fintype.sum_sum_type`, `Int.cast_natCast`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_mul`, `Nat.cast_nonneg`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Rat.cast_intCast`, `Rat.cast_mul`, `Rat.cast_natCast`, `Rat.cast_prod`, `Set.Finite.bddAbove`, `Set.Nonempty.image`, `Set.Nonempty.mono`, `Set.Subset.refl`, `Set.ext`, `Set.finite_range`, `Set.mem_range_self`, `Set.mem_univ`, `Set.prod_mono`, `map_intCast`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (36): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ENNReal.measurable_ofReal`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `integral_withDensity_eq_integral_toReal_smul`
- Mathlib.NumberTheory (1): `Int.Matrix.exists_ne_zero_int_vec_norm_le`
- Mathlib.Order (30): `Filter.Eventually.of_forall`, `Filter.eventually_all`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `ciSup_le`, `csSup_le`, `le_antisymm`, `le_ciSup`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (63): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.eventually_lt`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `LipschitzWith.continuous`, `Metric.ball_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_nhds_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuousAt_const`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `isClosed_tsupport`, `isClosed_univ`, `isCompact_sphere`, `isCompact_univ_pi`, `isOpen_univ`, `mem_interior_iff_mem_nhds`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 787 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
