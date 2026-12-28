---
note: "Perron-Cauchy-Viscosity-Solution"
lean_digest: "sha256:5e895c3c6290d8b6b8f313d5bb2238b38c5f15cfb2ba1354f5acc8d186d4de3c"
---

<!-- generated:start -->
# Proof of Perron's method for the Cauchy problem

The record of the Lean proof of [[Perron-Cauchy-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.perronSupremum_isViscositySolution`, in `PDEBase.HamiltonJacobi.PerronCauchy`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Perron-Subsolutions]]
- [[Perron-Supremum]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Classical-Solution-Is-Viscosity-Solution]]
- [[Viscosity-Subsolution-Supremum]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Even.pow_nonneg`, `abs_le`, `abs_of_pos`, `add_nonneg`, `add_sub_cancel`, `add_sub_cancel_left`, `even_two_mul`, `half_lt_self`, `half_pos`, `map_zero`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `nsmul_zero`, `one_ne_zero`, `pow_one`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (32): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.fun_add`, `HasDerivAt.fun_sub`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sub`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub_const`, `IsLocalMax.fderiv_eq_zero`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.trans`, `Set.mem_univ`
- Mathlib.Order (25): `Filter.Eventually.and`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `csSup_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (41): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.sub`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.max`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `continuousAt_congr`, `continuous_const`, `continuous_snd`, `dist_self`, `isCompact_sphere`, `isOpen_Ioi`, `isOpen_univ`

The proof also uses 406 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
