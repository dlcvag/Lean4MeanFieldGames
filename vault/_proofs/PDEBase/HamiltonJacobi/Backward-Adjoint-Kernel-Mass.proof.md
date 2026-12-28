---
note: "Backward-Adjoint-Kernel-Mass"
lean_digest: "sha256:c7a7a339f6aa66fc7d71c85ff38dd08ce9cf59c534f510533fbb219cfcd4d280"
---

<!-- generated:start -->
# Proof of The backward adjoint kernel has mass 1 at every time

The record of the Lean proof of [[Backward-Adjoint-Kernel-Mass]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.integral_backwardAdjointKernel_eq_one`, in `PDEBase.HamiltonJacobi.ViscousAdjoint`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Backward-Adjoint-Kernel]]
- [[Bounded-Hamiltonian]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Lagrangian-Gradients]]
- [[Periodic-Tonelli-Lagrangian]]
- [[Viscous-HJ-Bounded-Classical-Solution]]
- [[Regularized-Cauchy-Solution]]
- [[Tonelli-Legendre-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (26): `Finset.sum_congr`, `Finset.sum_const_zero`, `abs_lt`, `abs_of_neg`, `abs_of_pos`, `add_zero`, `div_neg_of_neg_of_pos`, `div_nonpos_of_nonpos_of_nonneg`, `div_pos`, `le_div_iff₀`, `lt_div_iff₀`, `map_zero`, `mul_left_cancel₀`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `neg_zero`, `one_div`, `one_mul`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_ne_zero_of_ne`, `sub_self`, `sub_zero`, `zero_apply`, `zero_le_one`
- Mathlib.Analysis (26): `ContDiff.comp`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.sub`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp`, `HasDerivAt.const_sub`, `HasDerivAt.deriv`, `HasDerivAt.div_const`, `HasDerivAt.sub_const`, `Monotone.deriv_nonneg`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.monotone`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `contDiff_const`, `contDiff_id`, `contDiff_snd`, `deriv_const'`, `fderiv_fun_const`, `fderiv_zero`, `hasDerivAt_id`, `inner_zero_right`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (23): `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `IntervalIntegrable.mul_const`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.continuousWithinAt_of_dominated`, `MeasureTheory.integral_mul_const`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_deriv_eq_sub`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_mul_const`, `intervalIntegral.integral_sub`, `intervalIntegral.integral_zero`, `measurableSet_Ioc`
- Mathlib.Order (20): `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.uIcc_of_le`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_or_gt_of_ne`, `max_eq_right`, `max_lt`, `min_eq_left`, `min_le_left`, `min_le_right`, `subset_rfl`
- Mathlib.Topology (34): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.inf`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.sup`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.comp_continuous`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousWithinAt.comp`, `ContinuousWithinAt.mono_of_mem_nhdsWithin`, `ContinuousWithinAt.prodMk`, `Ico_mem_nhds`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `Metric.continuousAt_iff`, `Real.dist_eq`, `continuousOn_univ`, `continuousWithinAt_const`, `continuousWithinAt_id`, `continuous_const`, `continuous_id`, `continuous_id'`, `isCompact_univ_pi`, `isOpen_Iio`, `mem_nhdsWithin`, `self_mem_nhdsWithin`

The proof also uses 420 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
