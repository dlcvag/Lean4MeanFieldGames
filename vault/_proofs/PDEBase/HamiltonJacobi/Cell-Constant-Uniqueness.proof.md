---
note: "Cell-Constant-Uniqueness"
lean_digest: "sha256:aa3d58ea8958694ccda1a91981a8e1e562d2ccb6dbb0806f023bb00da9633bf5"
---

<!-- generated:start -->
# Proof of Uniqueness of the cell constant

The record of the Lean proof of [[Cell-Constant-Uniqueness]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isCellConstant_unique`, in `PDEBase.HamiltonJacobi.CellProblem`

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

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Comparison-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Int.ceil_lt_add_one`, `Int.le_ceil`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_pos`, `add_sub_cancel_left`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_div_iff₀`, `div_mul_eq_mul_div`, `div_pos`, `inv_nonneg`, `inv_pos`, `lt_div_iff₀`, `mul_comm`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_pos`, `neg_neg_of_pos`, `neg_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `zero_add`
- Mathlib.Analysis (7): `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_le`
- Mathlib.Basic (2): `Real.coe_toNNReal`, `Real.le_coe_toNNReal`
- Mathlib.Data (9): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (19): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `max_lt_iff`, `min_le_left`, `min_le_right`, `not_lt`
- Mathlib.Topology (36): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.add`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `Filter.Tendsto.add`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.add`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `continuous_const`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
