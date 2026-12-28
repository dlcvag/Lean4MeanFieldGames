---
note: "Periodic-Homogenization-Oscillating-Uniform"
lean_digest: "sha256:55b4b8a814efe55eb8f0203c704654736fc4e1d0d5d52c3e7302e719d9810c1c"
---

<!-- generated:start -->
# Proof of Oscillating Cauchy problems have solutions with Lipschitz bounds uniform in epsilon

The record of the Lean proof of [[Periodic-Homogenization-Oscillating-Uniform]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.exists_uniform_lipschitz_solution_oscillating`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-Lipschitz-Data]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Int.ceil_lt_add_one`, `Int.le_ceil`, `abs_le`, `map_sub`, `neg_neg_of_pos`, `one_mul`, `one_pos`, `smul_apply`, `sub_add_cancel`, `sub_add_sub_cancel'`
- Mathlib.Analysis (7): `LinearIsometryEquiv.norm_map`, `PiLp.norm_apply_le`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `NNReal.coe_one`
- Mathlib.Data (8): `Int.cast_one`, `Int.cast_sub`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.refl`, `Set.ext`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Order (12): `LE.le.trans`, `LT.lt.le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_lt_iff`, `min_le_left`, `min_le_right`
- Mathlib.Topology (22): `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.uniformContinuous`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `UniformContinuous.comp`, `UniformContinuous.prodMk`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.mono`, `dist_comm`, `dist_sub_right`, `isCompact_univ_pi`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 261 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
