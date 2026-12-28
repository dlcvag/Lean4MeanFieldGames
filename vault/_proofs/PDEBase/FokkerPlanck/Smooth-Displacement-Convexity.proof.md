---
note: "Smooth-Displacement-Convexity"
lean_digest: "sha256:9867f2d55cd42a3cf7de0ade195b8b6abdd31c2ed5e7256c4685f4c7d41a53aa"
---

<!-- generated:start -->
# Proof of McCann's criterion for smooth displacement convexity on the torus

The record of the Lean proof of [[Smooth-Displacement-Convexity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.mccann_convex_geodesic`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Torus-Cell-Transport-Rule]]
- [[Density-Functional-First-Derivative]]
- [[Density-Functional-Second-Derivative]]
- [[McCann-Matrix-Trace-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.sum_congr`, `Finset.sum_eq_zero`, `abs_lt`, `add_zero`, `div_pos`, `one_mul`, `one_ne_zero`, `zero_add`
- Mathlib.Analysis (42): `ContDiff.continuous`, `ContDiffAt.differentiableAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.fderivWithin`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContDiffOn.sub`, `ContDiffOn.sum`, `ContinuousOn.norm`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.neg`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsOpen.uniqueDiffOn`, `IsPreconnected.convex`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_piLp`, `contDiffOn_univ`, `convexOn_of_deriv2_nonneg`, `fderivWithin_of_isOpen`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.LinearAlgebra (1): `Matrix.PosSemidef.one`
- Mathlib.MeasureTheory (13): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.setIntegral_nonneg`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (11): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.EqOn.eventuallyEq_of_mem`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_of_not_ge`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.mono`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_id`, `interior_subset`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_univ`

The proof also uses 380 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
