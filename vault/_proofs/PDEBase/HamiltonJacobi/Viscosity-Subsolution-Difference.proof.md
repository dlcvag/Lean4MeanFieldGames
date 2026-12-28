---
note: "Viscosity-Subsolution-Difference"
lean_digest: "sha256:8de8d41bf52f609d296ea18af849008e46e3c36dcfff5ee1e03e352adbae3b7c"
---

<!-- generated:start -->
# Proof of Difference of a viscosity sub- and supersolution

The record of the Lean proof of [[Viscosity-Subsolution-Difference]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySubsolution_sub_of_sub_sup`, in `PDEBase.HamiltonJacobi.FiniteSpeedLemmas`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (45): `Even.pow_nonneg`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_of_nonneg`, `add_apply`, `add_nonneg`, `add_sub_cancel_right`, `add_zero`, `div_pos`, `even_two_mul`, `half_lt_self`, `half_pos`, `inv_mul_le_iff₀`, `le_add_of_nonneg_right`, `map_sub`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_zero`, `nsmul_zero`, `one_div`, `one_ne_zero`, `pow_one`, `pow_pos`, `smul_add`, `smul_apply`, `smul_zero`, `sq_abs`, `sq_nonneg`, `sq_pos_of_ne_zero`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_self`, `sub_zero`, `two_ne_zero`, `two_smul`, `zero_add`, `zero_apply`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (38): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.pow`, `ContDiff.sub`, `Continuous.norm`, `DifferentiableAt.hasFDerivAt`, `Filter.Tendsto.norm`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_add`, `HasFDerivAt.norm_sq`, `HasFDerivAt.pow`, `HasFDerivAt.sub_const`, `Real.norm_of_nonneg`, `contDiff_const`, `contDiff_fst`, `contDiff_norm_sq`, `contDiff_snd`, `dist_eq_norm`, `hasDerivAt_pow`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `innerSL_apply_norm`, `inner_neg_left`, `inner_zero_right`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Data (4): `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.Geometry (1): `IsMaxFilter.eq_1`
- Mathlib.Order (22): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `StrictMono.tendsto_atTop`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_max_le_left`, `le_of_max_le_right`, `le_of_not_gt`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_lt`, `min_le_left`, `min_le_right`
- Mathlib.Topology (59): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearMap.add_comp`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_ring`, `ContinuousLinearMap.prod_ext`, `ContinuousLinearMap.sub_comp`, `ContinuousLinearMap.zero_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.sub`, `ContinuousWithinAt.tendsto`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.pow`, `Filter.Tendsto.sub`, `Filter.Tendsto.sub_const`, `IsCompact.bddAbove`, `IsCompact.exists_isMaxOn`, `IsCompact.image_of_continuousOn`, `IsCompact.prod`, `IsCompact.tendsto_subseq`, `IsLocalMax.eq_1`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.tendsto_atTop`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_const`, `continuous_fst`, `continuous_snd`, `dist_comm`, `dist_nonneg`, `dist_triangle`, `ge_of_tendsto`, `isOpen_univ`, `le_of_tendsto_of_tendsto`, `tendsto_const_nhds`, `tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 456 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
