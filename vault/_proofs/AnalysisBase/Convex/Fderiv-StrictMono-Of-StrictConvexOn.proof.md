---
note: "Fderiv-StrictMono-Of-StrictConvexOn"
lean_digest: "sha256:f563788b051fb6703ce56e4538174555634c38ce4872dfdf5bc3680d37d0cc5b"
---

<!-- generated:start -->
# Proof of Fréchet derivative of a strictly convex function is strictly monotone

The record of the Lean proof of [[Fderiv-StrictMono-Of-StrictConvexOn]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.fderiv_strictMono_of_strictConvexOn`, in `AnalysisBase.Convex.StrictMonotoneGradient`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `add_smul`, `add_sub_cancel`, `add_zero`, `neg_zero`, `one_smul`, `smul_add`, `smul_eq_mul`, `smul_eq_zero`, `smul_sub`, `sub_apply`, `sub_eq_zero`, `sub_nonneg`, `sub_smul`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (8): `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `StrictConvexOn.lt_slope_of_hasDerivAt`, `StrictConvexOn.slope_lt_of_hasDerivAt`, `convex_Icc`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (3): `LT.lt.trans`, `le_rfl`, `lt_of_not_ge`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
