---
note: "Brownian-Motion-Orthogonal-Increments"
lean_digest: "sha256:ae4b1eacbc8ded141e9ec7bbeb0396a2821d6b3f5722a826ba99d0ab98e046e9"
---

<!-- generated:start -->
# Proof of Orthogonality of Brownian increments

The record of the Lean proof of [[Brownian-Motion-Orthogonal-Increments]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.IsPreBrownianMotion.integral_inner_sub_sub_eq_zero`, in `AnalysisBase.Stochastic.BrownianMotionMoments`

## Prerequisites

### Used in the statement

- [[Brownian-Motion]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

- [[Brownian-Motion-Covariance]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Analysis (2): `inner_sub_left`, `inner_sub_right`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (3): `MeasureTheory.Integrable.sub`, `MeasureTheory.integral_add`, `MeasureTheory.integral_sub`
- Mathlib.Order (2): `le_of_not_gt`, `min_eq_right`

The proof also uses 122 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
