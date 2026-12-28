---
note: "Monotone-Scheme-Convergence"
lean_digest: "sha256:3f94aec9d76cb8f518a0f6eaf832d492a389e3e20c2004703e798ee243482ae4"
---

<!-- generated:start -->
# Proof of Limits of monotone, local and consistent schemes are viscosity solutions

The record of the Lean proof of [[Monotone-Scheme-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `NumericsBase.Schemes.monotoneScheme_limit_isStaticViscositySolution`, in `NumericsBase.Schemes.MonotoneSchemes`

## Prerequisites

### Used in the statement

- [[Approximation-Scheme-Conditions]]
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
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Touching]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `abs_add_le`, `abs_lt`, `abs_neg`, `abs_sub_le`, `add_halves`, `add_lt_add`, `add_sub_cancel`, `add_zero`, `div_pos`, `half_pos`, `map_zero`, `neg_zero`, `nsmul_zero`, `one_ne_zero`, `sq_pos_of_pos`, `sub_ne_zero`, `sub_pos`, `sub_self`, `sub_zero`, `two_ne_zero`, `zero_add`, `zero_apply`, `zero_pow`
- Mathlib.Analysis (22): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `DifferentiableAt.hasGradientAt`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasGradientAt.gradient`, `contDiff_const`, `contDiff_id`, `contDiff_norm_sq`, `hasFDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `norm_pos_iff`, `norm_zero`
- Mathlib.Data (7): `Finset.exists_max_image`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.mem_toFinset`, `Set.Finite.toFinset_nonempty`, `Set.Subset.antisymm`, `Set.nonempty_iff_ne_empty`
- Mathlib.Order (24): `Filter.Eventually.mono`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr'`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.sdiff_subset`, `le_max_right`, `le_of_not_gt`, `le_top`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (40): `Continuous.continuousOn`, `ContinuousAt.tendsto`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.neg`, `ContinuousOn.sub`, `Filter.Tendsto.add`, `Filter.Tendsto.neg`, `Iio_mem_nhds`, `IsCompact.cthickening`, `IsCompact.diff`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isMaxOn`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.continuousAt_iff`, `Metric.eventually_nhds_iff`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_cthickening_of_dist_le`, `Metric.self_subset_cthickening`, `Metric.tendsto_nhds`, `Metric.uniformContinuousOn_iff`, `Real.dist_eq`, `dist_comm`, `dist_triangle`, `ge_of_tendsto`, `le_of_tendsto`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 385 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
