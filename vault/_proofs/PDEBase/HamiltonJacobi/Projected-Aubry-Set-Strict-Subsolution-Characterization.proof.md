---
note: "Projected-Aubry-Set-Strict-Subsolution-Characterization"
lean_digest: "sha256:e319c00397f6bb48acffe983ebd7eaeb3e84c1a6e834dd518bf791849930ab1f"
---

<!-- generated:start -->
# Proof of Points outside the projected Aubry set carry strict subsolutions

The record of the Lean proof of [[Projected-Aubry-Set-Strict-Subsolution-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.not_mem_projectedAubrySet_iff`, in `PDEBase.HamiltonJacobi.AubrySet`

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
- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Projected-Aubry-Set]]

### Used only in the proof

- [[Notation]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Strong-Dual]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `Equiv.subRight_apply`, `Int.one_le_abs`, `abs_le`, `add_assoc`, `add_right_comm`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `half_lt_self`, `half_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (20): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add_const`, `HasFDerivAt.fderiv`, `LinearIsometryEquiv.continuous`, `PiLp.ext`, `PiLp.norm_apply_le`, `contDiff_const`, `differentiableAt_comp_add_right`, `dist_eq_norm`, `fderiv_add_const`, `fderiv_comp_add_right`, `norm_sub_le`
- Mathlib.Basic (2): `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (13): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.image_congr`, `Set.mem_image`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (25): `Eq.le`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `csSup_le`, `csSup_singleton`, `le_csSup`, `le_max_left`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (55): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `Equiv.tsum_eq`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.exists_isMinOn`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Real.dist_eq`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `continuous_sub_right`, `dist_add_right`, `dist_comm`, `dist_pos`, `dist_self`, `dist_triangle`, `eventually_nhdsWithin_iff`, `isCompact_sphere`, `isOpen_iff_mem_nhds`, `isOpen_univ`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tsum_congr`, `tsum_eq_single`, `tsum_nonneg`, `tsum_zero`

The proof also uses 407 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
