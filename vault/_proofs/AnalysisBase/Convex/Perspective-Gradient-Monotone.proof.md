---
note: "Perspective-Gradient-Monotone"
lean_digest: "sha256:be0427ea62f8afa13c177ba64581bb7fc3e39ba6a86d2842d52d2a56458776af"
---

<!-- generated:start -->
# Proof of Monotonicity of the gradient of the perspective, and its equality case

The record of the Lean proof of [[Perspective-Gradient-Monotone]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.perspective_monotone_nonneg`, in `AnalysisBase.Convex.Perspective`
- `AnalysisBase.Convex.perspective_monotone_eq_zero_iff`, in `AnalysisBase.Convex.Perspective`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Perspective-Function-Derivatives]]
- [[Perspective-Linear-Support-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (2): `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (1): `StrictConvexOn.convexOn`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 164 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
