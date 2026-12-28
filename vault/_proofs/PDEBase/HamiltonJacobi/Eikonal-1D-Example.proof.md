---
note: "Eikonal-1D-Example"
lean_digest: "sha256:db28a1d2093c74db47a762aa226451590966778bdca01887e318b261d3bd0330"
---

<!-- generated:start -->
# Proof of The one-dimensional eikonal example

The record of the Lean proof of [[Eikonal-1D-Example]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.not_exists_classical_eikonal_1d`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.one_sub_abs_isStaticViscositySolution_eikonal_1d`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.abs_sub_one_isStaticViscositySubsolution_eikonal_1d`, in `PDEBase.HamiltonJacobi.EikonalExamples`
- `PDEBase.HamiltonJacobi.abs_sub_one_not_isStaticViscositySupersolution_eikonal_1d`, in `PDEBase.HamiltonJacobi.EikonalExamples`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Norm-Eikonal-Viscosity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Finset.sum_congr`, `Finset.sum_singleton`, `abs_lt`, `abs_zero`, `add_zero`, `neg_zero`, `one_pos`, `sq_abs`, `zero_add`
- Mathlib.Analysis (4): `EuclideanSpace.norm_eq`, `Real.sqrt_sq_eq_abs`, `exists_deriv_eq_zero`, `mem_ball_zero_iff`
- Mathlib.Data (6): `Finset.univ_unique`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.ext`, `Set.mem_ofPred_eq`
- Mathlib.Order (6): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`, `Set.mem_Ioo`, `le_of_not_gt`
- Mathlib.Topology (7): `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `Metric.isOpen_ball`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 188 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
