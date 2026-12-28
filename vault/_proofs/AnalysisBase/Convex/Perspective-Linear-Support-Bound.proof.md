---
note: "Perspective-Linear-Support-Bound"
lean_digest: "sha256:bbdb124e5a3eda64e718be9284fdf08e391012c7105df0d4f8eee1c42886c71b"
---

<!-- generated:start -->
# Proof of Linear supporting inequality for the perspective (Lemma 2.2) and its equality case

The record of the Lean proof of [[Perspective-Linear-Support-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.perspective_tangent_le`, in `AnalysisBase.Convex.Perspective`
- `AnalysisBase.Convex.perspective_tangent_eq_iff`, in `AnalysisBase.Convex.Perspective`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `add_zero`, `div_le_iff₀`, `div_one`, `le_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_one`, `neg_eq_zero`, `neg_mul`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`
- Mathlib.Analysis (3): `ConvexOn.le_slope_of_hasDerivAt`, `ConvexOn.slope_le_of_hasDerivAt`, `StrictConvexOn.convexOn`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trichotomy`

The proof also uses 266 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
