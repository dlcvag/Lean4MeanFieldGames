---
note: "Strongly-Monotone-Derivative-Tangent-Bound"
lean_digest: "sha256:eb0aeacdca4b82aabd03fa1a94ae8f0f249108ce18a313fdd01096518e0a975c"
---

<!-- generated:start -->
# Proof of Tangent bound from a strongly monotone derivative

The record of the Lean proof of [[Strongly-Monotone-Derivative-Tangent-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.tangent_quad_le_of_strongMonotone`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.tangent_quad_le_of_strongMonotone_snd`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.tangent_quad_le_of_strongMonotone_gradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `add_sub_cancel`, `add_zero`, `le_of_mul_le_mul_left`, `map_sub`, `mul_one`, `mul_pow`, `neg_eq_zero`, `neg_zero`, `one_mul`, `one_pow`, `one_smul`, `pow_one`, `smul_eq_mul`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `zero_add`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (18): `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasFDerivAt.comp_hasDerivAt`, `Real.norm_of_nonneg`, `convex_Icc`, `hasDerivAt_id`, `hasDerivAt_pow`, `inner_sub_left`, `monotoneOn_of_hasDerivWithinAt_nonneg`, `norm_smul`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `LT.lt.le`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_of_not_gt`
- Mathlib.Topology (2): `ContinuousAt.continuousWithinAt`, `interior_Icc`

The proof also uses 303 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
