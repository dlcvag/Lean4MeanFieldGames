---
note: "Almost-Periodic-Effective-Hamiltonian-Locally-Lipschitz"
lean_digest: "sha256:2e147186e7c7c7849b9a8519c14bc4251c2fb3630885d87e24df8fa6b8ee401e"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian is locally Lipschitz

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Locally-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.locallyLipschitz_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianLipschitz`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Almost-Periodic-Approximate-Corrector]]
- [[Almost-Periodic-Hamiltonian]]
- [[Almost-Periodic-Coercive-Hamiltonian]]
- [[Almost-Periodic-Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Almost-Periodic-Cell-Constant]]
- [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]
- [[Almost-Periodic-Effective-Hamiltonian-Bounds]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `add_zero`, `le_of_forall_pos_le_add`, `neg_neg_of_pos`, `neg_zero`, `one_pos`, `zero_add`
- Mathlib.Analysis (7): `dist_eq_norm`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_le_insert'`, `norm_sub_le`, `norm_sub_rev`
- Mathlib.Basic (1): `Real.coe_toNNReal`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciSup_le`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`
- Mathlib.Topology (10): `BoundedContinuousFunction.norm_coe_le_norm`, `Filter.Tendsto.add`, `LipschitzOnWith.of_dist_le_mul`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Real.dist_eq`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 221 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
