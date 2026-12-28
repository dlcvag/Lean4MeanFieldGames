---
note: "Neumann-Viscosity-Example"
lean_digest: "sha256:43e9bfe9c26e5e2a155ab500a0658bef77fd033cb20a643ff4803c9bab0d4cee"
---

<!-- generated:start -->
# Proof of A Neumann problem whose boundary condition holds only in the viscosity sense

The record of the Lean proof of [[Neumann-Viscosity-Example]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.example_E6_deriv_one_ne_zero`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`
- `PDEBase.HamiltonJacobi.example_E6_isNeumannViscositySolution`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

## Prerequisites

### Used in the statement

- [[Boundary-Viscosity-Solution-One-Dimensional]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `div_neg_of_pos_of_neg`, `div_pos`, `neg_eq_zero`, `neg_zero`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_pos`, `sub_self`, `zero_lt_one`
- Mathlib.Analysis (18): `ContDiff.differentiable`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.neg`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.exp`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.neg`, `HasDerivAt.sub`, `IsLocalMax.deriv_eq_zero`, `IsLocalMin.deriv_eq_zero`, `Real.exp_lt_one_iff`, `Real.exp_zero`, `deriv.neg`, `hasDerivAt_id`, `hasDerivWithinAt_iff_tendsto_slope`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (14): `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `Set.sdiff_singleton_eq_self`, `le_max_of_le_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`, `min_le_of_left_le`, `min_le_of_right_le`
- Mathlib.Topology (9): `Ioo_mem_nhdsGT`, `Ioo_mem_nhdsLT`, `IsOpen.mem_nhds`, `closure_Ioo`, `frontier_Ioo`, `ge_of_tendsto`, `isOpen_Ioo`, `le_of_tendsto`, `self_mem_nhdsWithin`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
