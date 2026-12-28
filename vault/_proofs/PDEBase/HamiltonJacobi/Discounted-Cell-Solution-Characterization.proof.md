---
note: "Discounted-Cell-Solution-Characterization"
lean_digest: "sha256:9e7fa5d1a5d8e50cdc59a82472dec23f86c95a36cceada15579be3b3d94edff0"
---

<!-- generated:start -->
# Proof of The discounted cell solution is the unique bounded continuous solution, and it is periodic

The record of the Lean proof of [[Discounted-Cell-Solution-Characterization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.continuous_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`
- `PDEBase.HamiltonJacobi.isBounded_range_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`
- `PDEBase.HamiltonJacobi.isStaticViscositySolution_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`
- `PDEBase.HamiltonJacobi.eq_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`
- `PDEBase.HamiltonJacobi.isPeriodic_discountedCellSolution`, in `PDEBase.HamiltonJacobi.DiscountedCellEstimates`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Discounted-Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]

## Theorems used in the proof

- [[Discounted-Cell-Unique]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (4): `add_right_comm`, `add_zero`, `neg_zero`, `zero_add`
- Mathlib.Basic (2): `ExistsUnique.exists`, `ExistsUnique.unique`
- Mathlib.Data (1): `Set.Subset.antisymm`
- Mathlib.Order (4): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem'`
- Mathlib.Topology (12): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `continuous_const`, `continuous_id`, `isOpen_univ`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`

The proof also uses 103 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
