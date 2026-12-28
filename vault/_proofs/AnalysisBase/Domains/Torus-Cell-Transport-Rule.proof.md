---
note: "Torus-Cell-Transport-Rule"
lean_digest: "sha256:f1562852fca28794fcb4f2f00785febbc27577ff72b183ce8bd9eacc983bf3db"
---

<!-- generated:start -->
# Proof of Derivative of a cell integral along a flow

The record of the Lean proof of [[Torus-Cell-Transport-Rule]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.deriv_integral_cell_eq_matDeriv_add_div`, in `AnalysisBase.Domains.TorusVectorCalculus`
- `AnalysisBase.Domains.integral_divVec_eq_zero`, in `AnalysisBase.Domains.TorusVectorCalculus`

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

- [[Torus-C1-Integral-Partial-Derivative-Zero]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_zero`, `abs_lt`, `add_apply`, `add_zero`, `div_pos`, `one_ne_zero`, `smul_apply`, `zero_add`
- Mathlib.Analysis (30): `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.smul`, `ContDiffAt.differentiableAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.continuousOn`, `ContDiffOn.fderivWithin`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `Continuous.clm_apply`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp_hasDerivAt`, `IsOpen.uniqueDiffOn`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_piLp`, `fderivWithin_of_isOpen`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`
- Mathlib.Basic (1): `forall_true_left`
- Mathlib.Data (6): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_image`, `Set.mem_pi`, `Set.mem_univ`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage_emb`
- Mathlib.MeasureTheory (14): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.preimage`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_finsetSum`, `PiLp.volume_preserving_toLp`, `measurableSet_Ioc`
- Mathlib.Order (9): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `le_of_not_gt`, `le_trans`, `lt_of_not_ge`
- Mathlib.Topology (22): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.comp`, `ContinuousOn.mono`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Real.dist_eq`, `continuousOn_univ`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isCompact_univ_pi`, `isOpen_univ`

The proof also uses 345 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
