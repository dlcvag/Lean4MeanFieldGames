---
note: "Mass-Jacobian-Time-Invariance"
lean_digest: "sha256:d99ef92843119a0c5a9508b4a31dfa9413585d5e4f84e67daf5fd1dcde33dc57"
---

<!-- generated:start -->
# Proof of Time invariance of the Jacobian-weighted density along a flow

The record of the Lean proof of [[Mass-Jacobian-Time-Invariance]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.mass_mul_jacobian_time_deriv_eq_zero`, in `PDEBase.FokkerPlanck.PeriodicMassCoordinates`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `add_zero`, `map_add`, `mul_one`, `one_ne_zero`, `smul_eq_mul`, `zero_add`
- Mathlib.Analysis (33): `ContDiffAt.differentiableAt`, `ContDiffAt.fderiv_right`, `ContDiffAt.isSymmSndFDerivAt`, `ContDiffOn.clm_apply`, `ContDiffOn.comp`, `ContDiffOn.congr`, `ContDiffOn.contDiffAt`, `ContDiffOn.fderivWithin`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.comp`, `HasDerivAt.deriv`, `HasDerivAt.fun_mul`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsOpen.uniqueDiffOn`, `IsSymmSndFDerivAt.eq`, `contDiffOn_const`, `contDiffOn_fst`, `differentiableAt_const`, `differentiableAt_id`, `fderivWithin_of_isOpen`, `hasDerivAt_const`, `hasDerivAt_id`, `minSmoothness_of_isRCLikeNormedField`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `Filter.mp_mem`, `Filter.univ_mem'`, `le_rfl`, `le_trans`
- Mathlib.Topology (3): `IsOpen.mem_nhds`, `IsOpen.prod`, `isOpen_univ`

The proof also uses 232 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
