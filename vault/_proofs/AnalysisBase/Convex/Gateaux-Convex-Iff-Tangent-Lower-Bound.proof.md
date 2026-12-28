---
note: "Gateaux-Convex-Iff-Tangent-Lower-Bound"
lean_digest: "sha256:0dbb93f05f7676580be46a1fe9189cc006034ca42a9c777fe1e5b05d7059bda5"
---

<!-- generated:start -->
# Proof of Convexity via Gâteaux tangent lower bound

The record of the Lean proof of [[Gateaux-Convex-Iff-Tangent-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_iff_tangent_le`, in `AnalysisBase.Convex.GateauxConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `map_add`, `map_sub`, `map_zero`, `mul_add`, `mul_le_mul_of_nonneg_left`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_smul`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (2): `ConvexOn.le_slope_of_hasDerivAt`, `convex_Icc`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (2): `le_of_not_gt`, `le_rfl`

The proof also uses 229 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
