---
note: "Almost-Periodic-Effective-Hamiltonian-Even"
lean_digest: "sha256:0fc27be4c3c68d88f801c0e724529e62b2dbcaffb3720fb3ff9d685b6db76ef7"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian is even when H is convex and even in p

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Even]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.almostPeriodicEffectiveHamiltonian_neg`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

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
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Static-Viscosity-Solution]]

## Theorems used in the proof

- [[Almost-Periodic-Effective-Hamiltonian-Inf-Sup]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Almost-Periodic-Effective-Hamiltonian-Convex-Inf-Sup]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `abs_neg`, `le_of_forall_pos_le_add`, `map_neg`, `neg_neg`, `neg_zero`, `one_ne_zero`, `sub_nonpos`, `zero_add`
- Mathlib.Analysis (8): `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.neg`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.neg`, `Real.norm_eq_abs`, `mem_closedBall_zero_iff`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (4): `IsGLB.exists_between`, `le_antisymm`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (4): `Metric.isBounded_iff_subset_closedBall`, `UniformContinuous.comp`, `isOpen_univ`, `uniformContinuous_neg`

The proof also uses 221 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
