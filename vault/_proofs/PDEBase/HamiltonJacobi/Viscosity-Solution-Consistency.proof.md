---
note: "Viscosity-Solution-Consistency"
lean_digest: "sha256:a04b5374c70dcbcb0124146615719b9b634b87c785bcb0b85d40759209db954e"
---

<!-- generated:start -->
# Proof of Consistency of viscosity solutions

The record of the Lean proof of [[Viscosity-Solution-Consistency]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.viscositySubsolution_pde_le_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.viscositySupersolution_pde_ge_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.viscositySolution_pde_eq_zero_of_differentiableAt`, in `PDEBase.HamiltonJacobi.ViscosityBasics`
- `PDEBase.HamiltonJacobi.pde_eq_zero_of_contDiffOn_infty_viscosity`, in `PDEBase.HamiltonJacobi.ViscosityBasics`

## Prerequisites

### Used in the statement

- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]
- [[Viscosity-Solution]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Touching-By-C1-Function]]
- [[Viscosity-Smooth-Test-Equivalence]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `half_lt_self`, `half_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `one_mul`, `one_ne_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`
- Mathlib.Analysis (27): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiffBump.contDiff`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.tsupport_eq`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.differentiableAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.neg`, `Filter.EventuallyEq.hasFDerivAt_iff`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.differentiableAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `IsLocalMax.fderiv_eq_zero`, `fderiv_neg`, `hasDerivAt_const`, `hasDerivAt_id`, `hasFDerivAt_const`, `hasFDerivAt_id`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (9): `Filter.EventuallyEq.symm`, `Filter.HasBasis.mem_iff`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `le_antisymm`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (24): `Continuous.comp`, `Continuous.continuousAt`, `ContinuousAt.congr`, `ContinuousAt.mul`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.injective`, `ContinuousLinearEquiv.symm_apply_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.continuousAt`, `ContinuousOn.neg`, `Filter.Eventually.self_of_nhds`, `IsLocalMax.isLocalMaxOn`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `Metric.nhds_basis_closedBall`, `continuousAt_const`, `continuous_iff_continuousAt`, `eventually_nhdsWithin_iff`, `image_eq_zero_of_notMem_tsupport`, `isClosed_tsupport`, `isOpen_univ`

The proof also uses 243 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
