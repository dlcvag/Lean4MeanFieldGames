---
note: "Static-Viscosity-Solution-Consistency"
lean_digest: "sha256:a3e2cde1934bca5d1781eb78ced4d33f81bfbb19684a0e87e8a991f301dacc6b"
---

<!-- generated:start -->
# Proof of A static viscosity solution satisfies the equation where it is differentiable

The record of the Lean proof of [[Static-Viscosity-Solution-Consistency]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.staticViscositySubsolution_le_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.StaticViscosity`
- `PDEBase.HamiltonJacobi.staticViscositySupersolution_nonneg_of_differentiableAt`, in `PDEBase.HamiltonJacobi.StaticViscosity`
- `PDEBase.HamiltonJacobi.staticViscositySolution_eq_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.StaticViscosity`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `add_zero`, `neg_zero`, `zero_add`
- Mathlib.Data (1): `Set.mem_singleton`
- Mathlib.Order (5): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `le_antisymm`
- Mathlib.Topology (2): `nhdsWithin_le_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 84 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
