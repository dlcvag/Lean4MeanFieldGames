---
note: "Almost-Periodic-Effective-Hamiltonian-Continuous"
lean_digest: "sha256:b5936cad91167d8fa1fc603230dab6ad7bd26a284ab740ec65e35ada79a36b80"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian is continuous

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Continuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.continuous_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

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

- Mathlib.Algebra (8): `abs_le`, `abs_lt`, `add_zero`, `half_pos`, `neg_neg_of_pos`, `neg_zero`, `one_pos`, `zero_add`
- Mathlib.Analysis (5): `dist_eq_norm`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_sub_rev`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_univ`
- Mathlib.Order (17): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `ciSup_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `min_le_left`, `min_le_right`
- Mathlib.Topology (14): `BoundedContinuousFunction.norm_coe_le_norm`, `Filter.Tendsto.add`, `Metric.continuousAt_iff`, `Metric.uniformContinuousOn_iff`, `Metric.uniformContinuous_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuous_iff_continuousAt`, `dist_nonneg`, `dist_self`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 237 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
