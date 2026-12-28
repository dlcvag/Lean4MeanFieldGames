---
note: "Viscosity-Subsolution-Supremum"
lean_digest: "sha256:a6b181d35c8f096d6814b0f0796ddee33def797dca54f05abba1e9914bddaf76"
---

<!-- generated:start -->
# Proof of Supremum of time-dependent viscosity subsolutions

The record of the Lean proof of [[Viscosity-Subsolution-Supremum]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isViscositySubsolution_iSup`, in `PDEBase.HamiltonJacobi.ViscositySupremum`
- `PDEBase.HamiltonJacobi.isViscositySubsolution_sSup`, in `PDEBase.HamiltonJacobi.ViscositySupremum`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Right.add_pos_of_nonneg_of_pos`, `add_zero`, `div_pos`, `exists_nat_one_div_lt`, `half_lt_self`, `half_pos`, `map_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `nsmul_zero`, `one_div_le_one_div_of_le`, `one_ne_zero`, `pow_one`, `sq_abs`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_self`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (22): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub_const`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `dist_eq_norm`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `norm_zero`
- Mathlib.Data (6): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.to_subtype`, `Set.ext`, `Set.mem_univ`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (20): `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `exists_lt_of_lt_ciSup`, `iSup.eq_1`, `le_ciSup`, `le_max_left`, `le_of_lt`, `le_of_not_gt`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (32): `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `IsCompact.exists_isMaxOn`, `IsLocalMax.eq_1`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.tendsto_atTop`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_fst`, `continuous_snd`, `isOpen_univ`, `le_of_tendsto`

The proof also uses 382 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
