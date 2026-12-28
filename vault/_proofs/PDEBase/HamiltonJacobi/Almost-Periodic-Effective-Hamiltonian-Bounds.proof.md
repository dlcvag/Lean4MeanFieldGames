---
note: "Almost-Periodic-Effective-Hamiltonian-Bounds"
lean_digest: "sha256:698a74d10fdf741202a06aad63c5ac97cc79b77303fc27c4c896dfd77f056f96"
---

<!-- generated:start -->
# Proof of Rough bounds and coercivity of the almost periodic effective Hamiltonian

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_rough_bounds`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`
- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_coercive`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonian`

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
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `abs_le`, `add_zero`, `map_zero`, `one_pos`, `sub_nonneg`, `sub_nonpos`
- Mathlib.Analysis (3): `contDiffOn_const`, `fderiv_const_apply`, `mem_closedBall_zero_iff`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (8): `LE.le.trans`, `ciInf_le`, `le_ciInf`, `le_ciSup`, `le_max_left`, `le_max_right`, `le_rfl`, `lt_of_lt_of_le`
- Mathlib.Topology (6): `Bornology.IsBounded.subset`, `BoundedContinuousFunction.norm_coe_le_norm`, `Metric.isBounded_closedBall`, `Metric.mem_closedBall_self`, `isOpen_univ`, `uniformContinuous_const`

The proof also uses 145 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
