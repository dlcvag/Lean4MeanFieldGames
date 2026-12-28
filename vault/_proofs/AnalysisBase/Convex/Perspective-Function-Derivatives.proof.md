---
note: "Perspective-Function-Derivatives"
lean_digest: "sha256:66385d2cf45d66aa9a0a5cee4cdb10db3a4372d537d56664e4773248f91fcf2f"
---

<!-- generated:start -->
# Proof of Derivatives of the perspective of a function of one variable, and Euler's identity

The record of the Lean proof of [[Perspective-Function-Derivatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.hasFDerivAt_perspective`, in `AnalysisBase.Convex.Perspective`
- `AnalysisBase.Convex.perspective_euler`, in `AnalysisBase.Convex.Perspective`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `add_apply`, `add_zero`, `div_eq_mul_inv`, `div_one`, `mul_neg`, `mul_one`, `neg_mul`, `one_mul`, `one_ne_zero`, `smul_apply`, `zero_add`
- Mathlib.Analysis (9): `ContinuousLinearMap.hasFDerivAt`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.prodMk`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_inv`
- Mathlib.Order (1): `LT.lt.ne'`
- Mathlib.Topology (1): `ContinuousLinearMap.ext`

The proof also uses 194 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
