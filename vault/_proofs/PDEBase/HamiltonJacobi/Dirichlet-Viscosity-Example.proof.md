---
note: "Dirichlet-Viscosity-Example"
lean_digest: "sha256:065433e6e3320b0fc65210df69c14f617d3dfdebb1f572ca5f60b4227d57914c"
---

<!-- generated:start -->
# Proof of A Dirichlet problem with no classical solution

The record of the Lean proof of [[Dirichlet-Viscosity-Example]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_E4_no_classical_solution`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`
- `PDEBase.HamiltonJacobi.example_E4_id_isDirichletViscositySolution`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

## Prerequisites

### Used in the statement

- [[Boundary-Viscosity-Solution-One-Dimensional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `div_neg_of_pos_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_pos`, `sub_self`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (15): `ContDiff.differentiable`, `DifferentiableAt.differentiableWithinAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.neg`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.sub`, `IsLocalMax.deriv_eq_zero`, `IsLocalMin.deriv_eq_zero`, `deriv.neg`, `deriv_id`, `exists_deriv_eq_slope`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (13): `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `Set.Ioo_subset_Icc_self`, `Set.sdiff_singleton_eq_self`, `le_max_of_le_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`, `min_le_of_left_le`, `min_le_of_right_le`
- Mathlib.Topology (7): `Ioo_mem_nhdsLT`, `IsOpen.mem_nhds`, `closure_Ioo`, `frontier_Ioo`, `isOpen_Ioo`, `le_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 213 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
