---
note: "Geodesic-Derivative-Energy-Convexity"
lean_digest: "sha256:512ffe9469fa469e293d2e726ce00cd15f9b705ee85116146d7bdb8831f6db17"
---

<!-- generated:start -->
# Proof of Convexity of the squared k-th derivative energy along linear interpolation of lifts

The record of the Lean proof of [[Geodesic-Derivative-Energy-Convexity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.geodesic_iteratedDeriv_sq_convexOn`, in `PDEBase.FokkerPlanck.QuantileGeodesicConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_nonneg`, `sq_nonneg`, `zero_le_one`
- Mathlib.Analysis (18): `ContDiff.contDiffAt`, `ContDiff.continuous_iteratedDeriv`, `ContDiff.mul`, `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `HasDerivAt.mul_const`, `contDiff_const`, `convexOn_of_deriv2_nonneg`, `convex_univ`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `iteratedDeriv_const_mul`, `iteratedDeriv_fun_add`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (6): `Continuous.intervalIntegrable`, `IntervalIntegrable.add`, `intervalIntegral.integral_add`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_nonneg`
- Mathlib.Order (1): `le_rfl`
- Mathlib.Topology (9): `Continuous.mul`, `Continuous.pow`, `Continuous.sub`, `ContinuousOn.const_add`, `ContinuousOn.fun_add`, `ContinuousOn.fun_pow`, `ContinuousOn.mul_const`, `continuousOn_id'`, `continuous_const`

The proof also uses 187 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
