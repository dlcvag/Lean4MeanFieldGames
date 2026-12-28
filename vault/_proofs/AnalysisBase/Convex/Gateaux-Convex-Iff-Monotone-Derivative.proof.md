---
note: "Gateaux-Convex-Iff-Monotone-Derivative"
lean_digest: "sha256:27e787855e8ee9e78d5393b3d9a231720e3052895335e5fa9778f3423f8f4be9"
---

<!-- generated:start -->
# Proof of Convexity via monotonicity of the Gâteaux derivative

The record of the Lean proof of [[Gateaux-Convex-Iff-Monotone-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.convexOn_iff_monotone_gateaux`, in `AnalysisBase.Convex.GateauxConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gateaux-Convex-Iff-Tangent-Lower-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `add_zero`, `map_neg`, `mul_one`, `neg_eq_zero`, `neg_sub`, `neg_zero`, `nonneg_of_mul_nonneg_right`, `one_smul`, `smul_eq_mul`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (7): `DifferentiableAt.differentiableWithinAt`, `HasDerivAt.comp_sub_const`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.differentiableAt`, `MonotoneOn.convexOn_of_deriv`, `convex_Icc`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `Set.Ioo_subset_Icc_self`, `eq_or_lt_of_le`, `le_of_not_gt`, `le_rfl`
- Mathlib.Topology (2): `ContinuousAt.continuousWithinAt`, `interior_Icc`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
