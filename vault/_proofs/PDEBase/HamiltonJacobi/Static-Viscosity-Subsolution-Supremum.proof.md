---
note: "Static-Viscosity-Subsolution-Supremum"
lean_digest: "sha256:b4ee9334db0d1429bf2ddecd2ece74fb31f5c4d34269cb9c079d995b51308862"
---

<!-- generated:start -->
# Proof of Maximum and supremum of static viscosity subsolutions

The record of the Lean proof of [[Static-Viscosity-Subsolution-Supremum]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_max`, in `PDEBase.HamiltonJacobi.StaticSupremum`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_iSup`, in `PDEBase.HamiltonJacobi.StaticSupremum`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_sSup`, in `PDEBase.HamiltonJacobi.StaticSupremum`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_max`, in `PDEBase.HamiltonJacobi.StaticSupremum`
- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_add_iSup`, in `PDEBase.HamiltonJacobi.StaticSupremum`

## Prerequisites

### Used in the statement

- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subdifferential-Within]]
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_lt_iff₀`, `div_pos`, `exists_nat_gt`, `half_lt_self`, `half_pos`, `mul_nonneg_of_nonpos_of_nonpos`, `one_ne_zero`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_lt_self`, `sub_self`, `sub_zero`, `zero_apply`, `zero_pow`
- Mathlib.Analysis (23): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.fderiv`, `HasFDerivAt.inner`, `HasFDerivAt.sub_const`, `LinearIsometryEquiv.continuous`, `contDiff_const`, `contDiff_id`, `contDiff_norm_sq`, `dist_eq_norm`, `hasFDerivAt_id`, `inner_zero_left`, `inner_zero_right`, `norm_zero`, `real_inner_self_eq_norm_sq`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.to_subtype`, `Set.ext`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (24): `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `exists_lt_of_lt_ciSup`, `iSup.eq_1`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_top`, `le_total`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `min_le_left`, `min_le_right`
- Mathlib.Topology (32): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `IsCompact.exists_isMaxOn`, `IsLocalMax.eq_1`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.tendsto_atTop`, `continuous_fst`, `continuous_snd`, `isOpen_univ`, `le_of_tendsto`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 379 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
