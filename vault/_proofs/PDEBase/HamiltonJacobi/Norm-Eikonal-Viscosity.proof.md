---
note: "Norm-Eikonal-Viscosity"
lean_digest: "sha256:6ba3f2d8a1885a736a011d972d8c7ee54c4c5eb2ff5599259b208b8eb54038ca"
---

<!-- generated:start -->
# Proof of The norm and its negative as test cases for the eikonal equation

The record of the Lean proof of [[Norm-Eikonal-Viscosity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.norm_isStaticViscositySubsolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.norm_not_isStaticViscositySupersolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.norm_not_isStaticViscositySolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.neg_norm_isStaticViscositySolution_eikonal`, in `PDEBase.HamiltonJacobi.EikonalExamples`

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

- [[Norm-Frechet-Differentials]]
- [[Static-Viscosity-Reflection]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `abs_of_pos`, `add_zero`, `inv_mul_cancel₀`, `inv_pos`, `neg_neg_of_pos`, `neg_sub`, `neg_zero`, `one_pos`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (6): `Real.norm_eq_abs`, `mem_closedBall_zero_iff`, `norm_neg`, `norm_pos_iff`, `norm_smul`, `norm_zero`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.mem_singleton_iff`
- Mathlib.Order (6): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `LT.lt.ne'`, `le_of_not_gt`
- Mathlib.Topology (10): `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall_self`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 201 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
