---
note: "State-Constraint-Example"
lean_digest: "sha256:ee56118451d041b0e41f443c13c76f7a9f4ec324d4da2ebaffbb20e6fdc1f517"
---

<!-- generated:start -->
# Proof of A state-constraint problem on (-1, 1)

The record of the Lean proof of [[State-Constraint-Example]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_E2_zero_solves_interior`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`
- `PDEBase.HamiltonJacobi.example_E2_zero_not_stateConstraint`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`
- `PDEBase.HamiltonJacobi.example_E2_exp_isStateConstraint`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

## Prerequisites

### Used in the statement

- [[Boundary-Viscosity-Solution-One-Dimensional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_neg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_one`, `div_neg_of_pos_of_neg`, `div_pos`, `mul_one`, `neg_eq_zero`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_sub`
- Mathlib.Analysis (22): `ContDiff.differentiable`, `ContDiff.sub`, `DifferentiableAt.hasDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `IsLocalMax.deriv_eq_zero`, `IsLocalMin.deriv_eq_zero`, `Real.exp_le_one_iff`, `Real.exp_zero`, `contDiff_const`, `contDiff_id`, `deriv_const`, `deriv_const'`, `deriv_fun_sub`, `deriv_id''`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (13): `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.sdiff_singleton_eq_self`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`, `lt_of_not_ge`, `max_self`
- Mathlib.Topology (9): `Ioo_mem_nhdsGT`, `Ioo_mem_nhdsLT`, `IsOpen.mem_nhds`, `closure_Ioo`, `frontier_Ioo`, `ge_of_tendsto`, `isOpen_Ioo`, `le_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 223 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
