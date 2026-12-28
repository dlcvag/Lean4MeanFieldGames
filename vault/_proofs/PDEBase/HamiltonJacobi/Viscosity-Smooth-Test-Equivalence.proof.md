---
note: "Viscosity-Smooth-Test-Equivalence"
lean_digest: "sha256:525d6423cc5c3fdac4d5d0380bdad7e1da1f5494e37046bd5fad9a32c5ad42de"
---

<!-- generated:start -->
# Proof of Equivalence of C¹ and smooth test functions for viscosity solutions

The record of the Lean proof of [[Viscosity-Smooth-Test-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySubsolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.isViscositySupersolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.isViscositySolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_pos`, `add_zero`, `div_lt_div_of_pos_left`, `div_pos`, `half_le_self`, `half_pos`, `map_sub`, `map_zero`, `mul_div_cancel₀`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sq_pos_of_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_div`, `zero_pow`
- Mathlib.Analysis (47): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.mul`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.convolution_tendsto_right`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.tsupport_eq`, `ContDiffOn.contDiffAt`, `ContDiffOn.neg`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `contDiffAt_const`, `contDiff_const`, `contDiff_id`, `contDiff_iff_contDiffAt`, `contDiff_norm_sq`, `contDiff_one_iff_fderiv`, `dist_self_add_left`, `fderiv_neg`, `hasFDerivAt_const`, `hasFDerivAt_id`, `norm_pos_iff`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.MeasureTheory (2): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`
- Mathlib.Order (26): `Filter.Eventually.exists_forall_of_atTop`, `Filter.Eventually.of_forall`, `Filter.HasBasis.mem_iff`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.inter_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.tendsto_snd`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `not_lt`, `sup_of_le_left`
- Mathlib.Topology (51): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.injective`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `ContinuousWithinAt.continuousAt`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.div_const`, `Filter.Tendsto.prodMk_nhds`, `HasCompactSupport.mul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `IsCompact.diff`, `IsCompact.exists_isMaxOn`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.nhds_basis_closedBall`, `Metric.uniformContinuous_iff`, `continuous_fst`, `continuous_snd`, `dist_nonneg`, `dist_self`, `gt_mem_nhds`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isOpen_univ`, `le_of_tendsto`, `squeeze_zero`, `tendsto_iff_dist_tendsto_zero`

The proof also uses 489 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
