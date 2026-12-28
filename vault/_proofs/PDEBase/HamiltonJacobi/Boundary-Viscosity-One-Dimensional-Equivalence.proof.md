---
note: "Boundary-Viscosity-One-Dimensional-Equivalence"
lean_digest: "sha256:8427cc6e52e7e531b0a3bed159f59c080ca4922688c355acd9393d73114b85b7"
---

<!-- generated:start -->
# Proof of Definition E.1 in dimension one

The record of the Lean proof of [[Boundary-Viscosity-One-Dimensional-Equivalence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isBoundaryViscositySolution_one_iff`, in `PDEBase.HamiltonJacobi.BoundaryViscosity`

## Prerequisites

### Used in the statement

- [[Boundary-Viscosity-Solution]]
- [[Boundary-Viscosity-Solution-One-Dimensional]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Finset.sum_congr`, `Finset.sum_singleton`, `mul_comm`, `one_mul`, `one_ne_zero`
- Mathlib.Analysis (20): `ContDiff.comp`, `ContDiff.differentiable`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasGradientAt`, `EuclideanSpace.inner_eq_star_dotProduct`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasGradientAt.gradient`, `PiLp.proj_apply`, `hasDerivAt_id`, `hasGradientAt_iff_hasFDerivAt`, `innerSL_apply_apply`
- Mathlib.Data (1): `Finset.univ_unique`
- Mathlib.Topology (4): `ContinuousLinearEquiv.injective`, `ContinuousLinearMap.ext`, `Homeomorph.image_closure`, `Homeomorph.image_frontier`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
