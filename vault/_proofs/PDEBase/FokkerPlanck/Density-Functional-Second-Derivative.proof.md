---
note: "Density-Functional-Second-Derivative"
lean_digest: "sha256:4e46303c82ce359013026c188a3d76507ebd093243aa4848e9698838757254df"
---

<!-- generated:start -->
# Proof of Second derivative of a density functional along a smooth periodic flow

The record of the Lean proof of [[Density-Functional-Second-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.deriv2_integral_comp_density`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

## Prerequisites

### Used in the statement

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
- [[Material-Derivative-Divergence-Commutator]]
- [[Torus-C1-Cell-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `abs_lt`, `add_apply`, `div_pos`, `le_self_add`, `mul_add`, `mul_comm`, `neg_eq_iff_eq_neg`, `neg_eq_zero`, `neg_neg`, `one_ne_zero`, `smul_apply`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `zero_add`
- Mathlib.Analysis (48): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiffAt.differentiableAt`, `ContDiffOn.add`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.deriv_of_isOpen`, `ContDiffOn.fderivWithin`, `ContDiffOn.mul`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContDiffOn.sub`, `ContDiffOn.sum`, `Continuous.clm_apply`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.deriv`, `HasDerivAt.neg`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsOpen.uniqueDiffOn`, `PiLp.ext`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_piLp`, `contDiffOn_univ`, `contDiff_piLp`, `deriv_fun_mul`, `fderivWithin_of_isOpen`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (17): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.setIntegral_congr_fun`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (11): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.EqOn.eventuallyEq_of_mem`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`
- Mathlib.Topology (27): `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.mono`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`, `isOpen_Ioi`, `isOpen_univ`

The proof also uses 405 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
