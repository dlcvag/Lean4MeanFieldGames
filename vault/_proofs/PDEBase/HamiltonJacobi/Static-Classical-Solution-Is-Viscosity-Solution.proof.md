---
note: "Static-Classical-Solution-Is-Viscosity-Solution"
lean_digest: "sha256:8f76b9959cb8d241ff91075158253660a518b199987e15307c4b36ebe6b8c59c"
---

<!-- generated:start -->
# Proof of A classical C¹ solution of a static equation is a viscosity solution

The record of the Lean proof of [[Static-Classical-Solution-Is-Viscosity-Solution]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isStaticViscositySubsolution_of_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosity`
- `PDEBase.HamiltonJacobi.isStaticViscositySupersolution_of_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosity`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_of_contDiffOn`, in `PDEBase.HamiltonJacobi.StaticViscosity`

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

- Mathlib.Algebra (4): `add_zero`, `neg_zero`, `one_ne_zero`, `zero_add`
- Mathlib.Analysis (2): `ContDiffAt.differentiableAt`, `ContDiffOn.contDiffAt`
- Mathlib.Data (2): `Set.Subset.antisymm`, `Set.mem_singleton_iff`
- Mathlib.Order (6): `Eq.ge`, `Eq.le`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`
- Mathlib.Topology (6): `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 106 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
