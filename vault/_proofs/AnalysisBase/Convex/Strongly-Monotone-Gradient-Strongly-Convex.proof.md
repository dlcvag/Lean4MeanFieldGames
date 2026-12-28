---
note: "Strongly-Monotone-Gradient-Strongly-Convex"
lean_digest: "sha256:9b40bbc6d632b134133055f5c7eb50d370d8a688ea53142eb35ffd2f1f328860"
---

<!-- generated:start -->
# Proof of A strongly monotone gradient gives strong convexity

The record of the Lean proof of [[Strongly-Monotone-Gradient-Strongly-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_fderiv`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.strongConvexOn_of_strongMonotone_gradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Strongly-Monotone-Derivative-Tangent-Bound]]
- [[Subgradient-Field-Uniform-Convexity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `mul_pow`, `sq_abs`, `sub_apply`
- Mathlib.Analysis (5): `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `convex_univ`, `inner_sub_left`, `norm_smul`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 190 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
