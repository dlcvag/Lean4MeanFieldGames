---
note: "Cauchy-Existence-Uniqueness-Lipschitz"
lean_digest: "sha256:7d0c04273987c0289bae3d9b10d70118081a6efbc05af946c3f890ac16d3a820"
---

<!-- generated:start -->
# Proof of Existence, uniqueness and Lipschitz regularity for the Cauchy problem

The record of the Lean proof of [[Cauchy-Existence-Uniqueness-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.cauchy_existence_uniqueness_lipschitz`, in `PDEBase.HamiltonJacobi.CauchyExistenceUniqueness`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Cauchy-Lipschitz-Estimates]]
- [[Cauchy-Lipschitz-Bounded-Data]]
- [[Cauchy-Existence-Perron-Lipschitz]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `Real.norm_eq_abs`, `mem_closedBall_zero_iff`
- Mathlib.Order (2): `LE.le.trans`, `le_max_left`
- Mathlib.Topology (2): `Bornology.IsBounded.subset`, `Metric.isBounded_closedBall`

The proof also uses 84 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
