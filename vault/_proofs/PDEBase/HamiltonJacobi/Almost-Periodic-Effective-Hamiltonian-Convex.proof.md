---
note: "Almost-Periodic-Effective-Hamiltonian-Convex"
lean_digest: "sha256:8bd538e389d8f7841607ad6886c8de9306a7899ee2fc37eea129cf778c8ba3d0"
---

<!-- generated:start -->
# Proof of The almost periodic effective Hamiltonian is convex when H is convex in p

The record of the Lean proof of [[Almost-Periodic-Effective-Hamiltonian-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.IsAlmostPeriodicCoerciveHamiltonian.convexOn_almostPeriodicEffectiveHamiltonian`, in `PDEBase.HamiltonJacobi.AlmostPeriodicEffectiveHamiltonianProperties`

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

- Mathlib.Algebra (14): `abs_add_le`, `abs_mul`, `abs_nonneg`, `add_le_add`, `le_of_forall_pos_le_add`, `map_add`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `one_ne_zero`, `smul_add`, `sub_eq_zero_of_eq`, `sub_nonpos`, `zero_add`
- Mathlib.Analysis (12): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.differentiable`, `ContDiff.mul`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.add`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `Real.norm_eq_abs`, `contDiff_const`, `convex_univ`, `mem_closedBall_zero_iff`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `IsGLB.exists_between`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (5): `Bornology.IsBounded.subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `UniformContinuous.add`, `UniformContinuous.comp`, `isOpen_univ`

The proof also uses 254 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
