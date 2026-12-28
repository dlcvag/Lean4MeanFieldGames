---
note: "Static-Viscosity-Test-Function-Equivalence"
lean_digest: "sha256:2c4bf5ba769b9ca95c820f23740e5343d3d31c8bbfe8e403ec84d02ea14c4484"
---

<!-- generated:start -->
# Proof of Static viscosity solutions by test functions

The record of the Lean proof of [[Static-Viscosity-Test-Function-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff_strictLocalMax`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff_strictLocalMin`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff_strictLocal`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiff_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiff_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiff_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_iff_contDiffOn_infty`, in `PDEBase.HamiltonJacobi.StaticViscosityTest`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Touching]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `OfNat.ofNat_ne_zero`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_lt_div_of_pos_left`, `div_pos`, `half_le_self`, `half_pos`, `map_neg`, `map_zero`, `mul_div_cancel₀`, `mul_pos`, `neg_neg`, `neg_neg_of_pos`, `neg_nonpos`, `neg_zero`, `nsmul_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sq_pos_of_pos`, `sub_ne_zero`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_pow`
- Mathlib.Analysis (40): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.contDiff_normed`, `ContDiffBump.convolution_tendsto_right`, `ContDiffBump.dist_normed_convolution_le`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffOn.of_le`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.hasFDerivAt_convolution_right`, `HasFDerivAt.add`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `LinearIsometryEquiv.continuous`, `PiLp.norm_single`, `contDiff_const`, `contDiff_id`, `contDiff_norm_sq`, `contDiff_one_iff_fderiv`, `dist_eq_norm`, `fderiv_neg`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_neg_left`, `norm_pos_iff`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_prod`, `Set.mem_univ`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.MeasureTheory (2): `Continuous.aestronglyMeasurable`, `Continuous.locallyIntegrable`
- Mathlib.Order (26): `Filter.Eventually.exists_forall_of_atTop`, `Filter.Eventually.of_forall`, `Filter.HasBasis.mem_iff`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_iff_exists_mem`, `Filter.inter_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_id`, `Filter.tendsto_snd`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (48): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.div_const`, `Filter.Tendsto.prodMk_nhds`, `HasCompactSupport.mul_right`, `HasCompactSupport.uniformContinuous_of_continuous`, `IsCompact.diff`, `IsCompact.exists_isMaxOn`, `IsLocalMax.eq_1`, `IsLocalMin.eq_1`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall_self`, `Metric.nhds_basis_closedBall`, `Metric.uniformContinuous_iff`, `continuous_fst`, `continuous_snd`, `dist_nonneg`, `eventually_nhdsWithin_iff`, `gt_mem_nhds`, `isOpen_univ`, `le_of_tendsto`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `squeeze_zero`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_sub_nhds_zero_iff`

The proof also uses 498 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
