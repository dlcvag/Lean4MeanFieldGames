---
note: "Lipschitz-Gradient-Descent-Lemma"
lean_digest: "sha256:63a2256d1528dba3ceb996fb183d82caafadab12148226dcd46327c64bf30a47"
---

<!-- generated:start -->
# Proof of Descent lemma for a Lipschitz derivative

The record of the Lean proof of [[Lipschitz-Gradient-Descent-Lemma]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.abs_sub_tangent_le_of_lipschitz`, in `AnalysisBase.Convex.GradientQuadraticBounds`
- `AnalysisBase.Convex.abs_sub_inner_le_of_lipschitz_gradient`, in `AnalysisBase.Convex.GradientQuadraticBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `OfNat.ofNat_ne_zero`, `abs_le`, `add_sub_cancel`, `add_zero`, `map_sub`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_mul`, `neg_zero`, `one_mul`, `one_pow`, `one_smul`, `pow_one`, `sub_apply`, `sub_self`, `zero_add`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (21): `ContinuousLinearMap.le_opNorm`, `HasDerivAt.add`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.mul_const`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `HasFDerivAt.comp_hasDerivAt`, `LinearIsometryEquiv.norm_map`, `Real.norm_of_nonneg`, `convex_Icc`, `hasDerivAt_id`, `hasDerivAt_pow`, `monotoneOn_of_hasDerivWithinAt_nonneg`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (4): `LT.lt.le`, `Set.left_mem_Icc`, `Set.right_mem_Icc`, `le_of_not_gt`
- Mathlib.Topology (2): `ContinuousAt.continuousWithinAt`, `interior_Icc`

The proof also uses 293 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
