---
note: "Effective-Hamiltonian-Convex"
lean_digest: "sha256:1de367c4456048845b44d4886784a0d435f846c1fe8e749067b6dc9dc3a1f330"
---

<!-- generated:start -->
# Proof of Convexity, an almost-everywhere formula and evenness of the effective Hamiltonian

The record of the Lean proof of [[Effective-Hamiltonian-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.convexOn_effectiveHamiltonian`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.isLeast_effectiveHamiltonian_ae`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`
- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.effectiveHamiltonian_neg`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianConvex`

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
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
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

- Mathlib.Algebra (48): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_mul`, `add_smul`, `add_sub_right_comm`, `add_zero`, `div_pos`, `half_pos`, `ite_mul`, `le_abs_self`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_zero`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_abs_le`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `smul_add`, `smul_eq_mul`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_apply`, `zero_sub`
- Mathlib.Analysis (53): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `ConvexOn.continuousOn`, `ConvexOn.map_integral_le`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `IsCompact.exists_bound_of_continuousOn`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_id`, `convex_univ`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `gradient.eq_1`, `hasFDerivAt_const`, `hasFDerivAt_id`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_neg`, `norm_smul`
- Mathlib.Basic (3): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (36): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ENNReal.measurable_ofReal`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `integral_withDensity_eq_integral_toReal_smul`
- Mathlib.Order (16): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (47): `Continuous.abs`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `LipschitzWith.continuous`, `Metric.ball_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isClosed_univ`, `isCompact_univ_pi`, `isOpen_univ`, `tsupport.eq_1`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 484 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
