---
note: "Periodic-Mass-Coordinates-Dictionary"
lean_digest: "sha256:7739251a2c856ee6c4877d74c99253e7e0807c998e8fec6443f761f9c949f749"
---

<!-- generated:start -->
# Proof of The mass-coordinate dictionary on the circle

The record of the Lean proof of [[Periodic-Mass-Coordinates-Dictionary]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.periodic_mass_coordinates_dictionary`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `eq_inv_of_mul_eq_one_left`, `mul_assoc`, `mul_one`, `one_ne_zero`, `zero_add`
- Mathlib.Analysis (37): `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiffAt.comp`, `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffAt.prodMk`, `ContDiffOn.clm_apply`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.fderivWithin`, `ContDiffOn.of_le`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.add_const`, `HasDerivAt.comp`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.uniqueDiffOn`, `IsSymmSndFDerivAt.eq`, `contDiffAt_const`, `contDiffAt_id`, `contDiffOn_const`, `contDiff_iff_contDiffAt`, `differentiableAt_const`, `differentiableAt_id`, `fderivWithin_of_isOpen`, `hasDerivAt_const`, `hasDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (2): `Nat.cast_one`, `Set.mem_univ`
- Mathlib.MeasureTheory (3): `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegral.integral_comp_mul_deriv`, `intervalIntegral.integral_congr`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`, `le_trans`
- Mathlib.Topology (9): `Continuous.continuousOn`, `Continuous.mul`, `Continuous.prodMk`, `ContinuousOn.comp_continuous`, `IsOpen.mem_nhds`, `IsOpen.prod`, `continuous_const`, `continuous_id`, `isOpen_univ`

The proof also uses 194 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
