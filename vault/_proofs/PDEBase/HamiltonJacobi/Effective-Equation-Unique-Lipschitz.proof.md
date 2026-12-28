---
note: "Effective-Equation-Unique-Lipschitz"
lean_digest: "sha256:e1d50779f3e995465875f5cebb5b49fdde82884f70ae7f7133d0e904c9db4509"
---

<!-- generated:start -->
# Proof of Uniqueness for the effective equation among Lipschitz solutions

The record of the Lean proof of [[Effective-Equation-Unique-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.effective_solution_unique_of_lipschitz`, in `PDEBase.HamiltonJacobi.PeriodicHomogenizationExistence`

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
- [[Effective-Hamiltonian]]
- [[Mathlib-Strong-Dual]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Existence-Uniqueness-No-Structure]]
- [[Effective-Hamiltonian-Properties]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (3): `LinearIsometryEquiv.continuous`, `dist_zero_right`, `isBounded_iff_forall_norm_le`
- Mathlib.Data (1): `Set.mem_univ`
- Mathlib.Order (1): `Set.Ioo_subset_Ioi_self`
- Mathlib.Topology (17): `Continuous.comp`, `Continuous.continuousOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_subset_closedBall`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `isOpen_Ioo`, `isOpen_univ`, `uniformContinuous_snd`

The proof also uses 135 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
