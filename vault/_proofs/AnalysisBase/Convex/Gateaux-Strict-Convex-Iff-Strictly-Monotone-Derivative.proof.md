---
note: "Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative"
lean_digest: "sha256:45f010f431a0de3cb68be2954d4157b92e0f29ae7c98bbc6440eaec51f1f0fae"
---

<!-- generated:start -->
# Proof of Strict convexity via strict monotonicity of the Gâteaux derivative

The record of the Lean proof of [[Gateaux-Strict-Convex-Iff-Strictly-Monotone-Derivative]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strictConvexOn_iff_strictMono_gateaux`, in `AnalysisBase.Convex.GateauxConvexity`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Gateaux-Strict-Convex-Iff-Strict-Tangent-Lower-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `add_zero`, `map_neg`, `mul_one`, `neg_eq_zero`, `neg_sub`, `neg_zero`, `one_smul`, `pos_of_mul_pos_right`, `smul_eq_mul`, `smul_eq_zero`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_ne_one`, `zero_smul`
- Mathlib.Analysis (5): `HasDerivAt.comp_sub_const`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Icc`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `Set.Ioo_subset_Icc_self`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (2): `ContinuousAt.continuousWithinAt`, `interior_Icc`

The proof also uses 260 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
