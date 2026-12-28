---
note: "Bregman-Divergence-Properties"
lean_digest: "sha256:9f4bec73f50aa21563901d61b3a019ab7ff9c3764adb7ac0724283a447451851"
---

<!-- generated:start -->
# Proof of Properties of the Bregman divergence

The record of the Lean proof of [[Bregman-Divergence-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.bregman_nonneg`, in `AnalysisBase.Convex.Bregman`
- `AnalysisBase.Convex.bregman_eq_zero_iff`, in `AnalysisBase.Convex.Bregman`
- `AnalysisBase.Convex.bregman_three_point`, in `AnalysisBase.Convex.Bregman`
- `AnalysisBase.Convex.bregman_self`, in `AnalysisBase.Convex.Bregman`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Bregman-Divergence]]
- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `inv_one`, `map_sub`, `map_zero`, `mul_one`, `one_mul`, `smul_sub`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (5): `AffineMap.hasDerivAt_lineMap`, `ConvexOn.comp_affineMap`, `ConvexOn.le_slope_of_hasDerivAt`, `HasFDerivAt.comp_hasDerivAt`, `StrictConvexOn.convexOn`
- Mathlib.Data (6): `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `AffineMap.lineMap_apply_one`, `AffineMap.lineMap_apply_zero`
- Mathlib.Order (1): `le_of_not_gt`

The proof also uses 251 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
