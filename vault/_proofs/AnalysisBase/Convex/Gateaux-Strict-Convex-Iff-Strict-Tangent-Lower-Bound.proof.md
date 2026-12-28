---
note: "Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound"
lean_digest: "sha256:ae7a29f5e52c2ca4446f0ad775db90a39a8277365e9f5cf12ac9e8193a020818"
---

<!-- generated:start -->
# Proof of Strict convexity via strict Gâteaux tangent lower bound

The record of the Lean proof of [[Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strictConvexOn_iff_tangent_lt`, in `AnalysisBase.Convex.GateauxConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Convex-On]]

## Theorems used in the proof

- [[Gateaux-Convex-Iff-Tangent-Lower-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `map_add`, `map_sub`, `map_zero`, `mul_add`, `mul_lt_mul_of_pos_left`, `mul_one`, `neg_eq_zero`, `one_mul`, `one_smul`, `smul_eq_mul`, `smul_eq_zero`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (1): `StrictConvexOn.convexOn`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (3): `LT.lt.le`, `LT.lt.ne'`, `lt_of_not_ge`

The proof also uses 259 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
