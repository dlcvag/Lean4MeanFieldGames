---
note: "Viscosity-Terminal-Time-Extrema"
lean_digest: "sha256:3905c23caa7d2b2667d152bec6dcbb6e6da02b97e8426ec88cad8b17f638a40c"
---

<!-- generated:start -->
# Proof of Viscosity inequalities at the terminal time

The record of the Lean proof of [[Viscosity-Terminal-Time-Extrema]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySubsolution_terminal_max`, in `PDEBase.HamiltonJacobi.ViscosityTerminal`
- `PDEBase.HamiltonJacobi.viscositySupersolution_terminal_min`, in `PDEBase.HamiltonJacobi.ViscosityTerminal`
- `PDEBase.HamiltonJacobi.viscositySolution_terminal_extrema`, in `PDEBase.HamiltonJacobi.ViscosityTerminal`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_of_pos`, `add_apply`, `add_zero`, `div_one`, `div_pos`, `half_le_self`, `half_lt_self`, `half_pos`, `le_div_iff₀`, `map_zero`, `mul_one`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `nsmul_zero`, `one_mul`, `one_ne_zero`, `pow_one`, `smul_apply`, `smul_zero`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_neg_eq_add`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_div`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (47): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.mul`, `ContDiffBump.contDiff`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.tsupport_eq`, `ContDiffOn.contDiffAt`, `ContDiffOn.div`, `ContDiffOn.sub`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.const_sub`, `HasDerivAt.div`, `HasFDerivAt.add`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `contDiffAt_const`, `contDiffOn_const`, `contDiffOn_id`, `contDiff_const`, `contDiff_fst`, `contDiff_iff_contDiffAt`, `contDiff_norm_sq`, `contDiff_one_iff_fderiv`, `contDiff_snd`, `dist_self_sub_left`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `norm_pos_iff`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (5): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.prod_mono`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (25): `Filter.Eventually.of_forall`, `Filter.HasBasis.mem_iff`, `Filter.Tendsto.comp`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Ioo_subset_Ioc_self`, `Set.sdiff_subset`, `le_antisymm`, `le_max_left`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`, `sup_of_le_left`
- Mathlib.Topology (59): `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.continuousWithinAt`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.tendsto`, `ContinuousAt.preimage_mem_nhds`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.div`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `ContinuousWithinAt.sub`, `Filter.Eventually.self_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.div_const`, `Filter.Tendsto.prodMk_nhds`, `IsCompact.diff`, `IsCompact.exists_isMaxOn`, `IsCompact.inter_right`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.eq_1`, `IsLocalMaxOn.isLocalMax`, `IsOpen.inter`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.continuousWithinAt_iff`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.nhds_basis_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_nonneg`, `dist_self`, `eventually_nhdsWithin_iff`, `image_eq_zero_of_notMem_tsupport`, `isClosed_le`, `isClosed_tsupport`, `isOpen_Iio`, `isOpen_Ioo`, `isOpen_lt`, `isOpen_univ`, `le_of_tendsto`, `squeeze_zero`, `tendsto_iff_dist_tendsto_zero`

The proof also uses 500 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
