---
note: "Density-Functional-First-Derivative"
lean_digest: "sha256:e32b94bc42cbaa05edf071e405fe70db312e2e3f648c6097fd04a982b8d415cd"
---

<!-- generated:start -->
# Proof of First derivative of a density functional along a smooth periodic flow

The record of the Lean proof of [[Density-Functional-First-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.deriv_integral_comp_density`, in `PDEBase.FokkerPlanck.SmoothDisplacementConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Torus-Eulerian-Calculus]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Torus-Cell-Transport-Rule]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `add_apply`, `neg_eq_zero`, `one_ne_zero`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (17): `ContDiff.differentiable`, `ContDiffAt.differentiableAt`, `ContDiffOn.comp`, `ContDiffOn.contDiffAt`, `ContDiffOn.of_le`, `ContDiffOn.prodMk`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.deriv`, `HasFDerivAt.fderiv`, `contDiffOn_const`, `contDiffOn_id`, `contDiffOn_univ`, `contDiff_piLp`, `fderiv_fun_mul`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.MeasureTheory (1): `MeasureTheory.integral_neg`
- Mathlib.Order (1): `le_refl`
- Mathlib.Topology (2): `IsOpen.mem_nhds`, `isOpen_Ioi`

The proof also uses 259 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
