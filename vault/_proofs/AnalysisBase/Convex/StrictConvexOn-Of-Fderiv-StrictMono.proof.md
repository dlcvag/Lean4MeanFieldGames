---
note: "StrictConvexOn-Of-Fderiv-StrictMono"
lean_digest: "sha256:1bc4ad66bb57d451446d29bd749cdf957636de94edb0c480ee10313f5fcd56a2"
---

<!-- generated:start -->
# Proof of Strict convexity from strict monotonicity of the Fréchet derivative

The record of the Lean proof of [[StrictConvexOn-Of-Fderiv-StrictMono]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.strictConvexOn_of_fderiv_strictMono`, in `AnalysisBase.Convex.StrictMonotoneGradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (21): `add_sub_cancel`, `add_zero`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_zero`, `one_ne_zero`, `one_smul`, `smul_eq_mul`, `smul_eq_zero`, `smul_sub`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_smul`, `zero_add`, `zero_le_one`, `zero_smul`
- Mathlib.Analysis (9): `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `StrictMonoOn.strictConvexOn_of_deriv`, `convex_Icc`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (3): `le_of_lt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (2): `ContinuousAt.continuousWithinAt`, `interior_subset`

The proof also uses 223 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
