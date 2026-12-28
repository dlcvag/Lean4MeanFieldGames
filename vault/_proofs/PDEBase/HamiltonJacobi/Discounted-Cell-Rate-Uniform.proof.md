---
note: "Discounted-Cell-Rate-Uniform"
lean_digest: "sha256:e93d6f638d7c91eaf2acc2b7209964f7d1c2a177057593ac9ee5d7ff9e065339"
---

<!-- generated:start -->
# Proof of Rate of the discounted approximation, uniformly for p in a ball

The record of the Lean proof of [[Discounted-Cell-Rate-Uniform]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_rate_uniform`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`
- `PDEBase.HamiltonJacobi.exists_discountedCellSolution_rate_uniform`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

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
- [[Periodic-Coercive-Hamiltonian]]
- [[Discounted-Cell-Solution]]
- [[Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Effective-Hamiltonian-Characterization]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Effective-Hamiltonian-Properties]]
- [[Discounted-Cell-Solution-Characterization]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (31): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `abs_mul`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_one`, `inv_nonneg`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_abs_le`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (10): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_nonneg`, `norm_sub_le`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (36): `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousOn`, `Continuous.sub`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuous_const`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 331 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
