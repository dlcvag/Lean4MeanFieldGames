---
note: "Discounted-Cell-Problem"
lean_digest: "sha256:b8ed8826abd258d058db0fc4f0a58fb233683d3e7a6b27034822523a59765c79"
---

<!-- generated:start -->
# Proof of The discounted cell problem with bounds uniform in the discount

The record of the Lean proof of [[Discounted-Cell-Problem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsPeriodicCoerciveHamiltonian.exists_discounted_solution`, in `PDEBase.HamiltonJacobi.CellProblemExistence`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Coercive-Static-Hamiltonian]]
- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Perron-Static-Subsolutions]]
- [[Perron-Static-Supremum]]

## Theorems used in the proof

- [[Perron-Static-Viscosity-Solution]]
- [[Perron-Static-Uniqueness]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Sup-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_div`, `abs_le`, `abs_mul`, `abs_of_pos`, `add_right_comm`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_one`, `inv_nonneg`, `inv_pos`, `le_div_iff₀`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg_of_pos_of_neg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `zero_add`
- Mathlib.Analysis (9): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (11): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_compl_iff`, `Set.mem_setOf_eq`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (21): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciSup_le`, `le_ciInf`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (42): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousOn`, `Continuous.prodMk`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.isBounded_Icc`, `Metric.isBounded_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_id`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 331 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
