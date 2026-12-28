---
note: "Discounted-Cell-Unique"
lean_digest: "sha256:06cf2c0177856c11011eefeb99cd704415d395b83ca249940367edbef9896b60"
---

<!-- generated:start -->
# Proof of Uniqueness for the discounted cell problem

The record of the Lean proof of [[Discounted-Cell-Unique]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.existsUnique_discounted_solution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Discounted-Cell-Problem]]
- [[Static-Viscosity-Comparison-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `abs_mul`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_one`, `inv_nonneg`, `inv_pos`, `le_div_iff₀`, `mul_comm`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `zero_add`
- Mathlib.Analysis (7): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (18): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_antisymm`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (28): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 304 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
