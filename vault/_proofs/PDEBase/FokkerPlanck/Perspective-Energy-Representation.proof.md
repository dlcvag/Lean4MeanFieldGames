---
note: "Perspective-Energy-Representation"
lean_digest: "sha256:e6a03e38b0552c77d0d005234cfdcb81e041ddef20464949359476320bbbcbf8"
---

<!-- generated:start -->
# Proof of Density energies in mass coordinates

The record of the Lean proof of [[Perspective-Energy-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.integral_comp_density_eq_integral_volumePerspective`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `eq_one_div_of_mul_eq_one_left`, `one_ne_zero`, `zero_add`
- Mathlib.Analysis (3): `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `DifferentiableAt.hasDerivAt`
- Mathlib.MeasureTheory (3): `Function.Periodic.intervalIntegral_add_eq`, `intervalIntegral.integral_comp_mul_deriv`, `intervalIntegral.integral_congr`
- Mathlib.Order (1): `le_rfl`
- Mathlib.Topology (2): `Continuous.continuousOn`, `ContinuousOn.comp_continuous`

The proof also uses 85 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
