---
note: "Legendre-Maximizer-Eq-Neg-Gradient"
lean_digest: "sha256:671c749c7181c87431564424538dc9ad1b070cc929e6be8dcfb5d9bd28008db2"
---

<!-- generated:start -->
# Proof of Maximizer of the signed Legendre transform

The record of the Lean proof of [[Legendre-Maximizer-Eq-Neg-Gradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.legendre_maximizer_eq_neg_gradient`, in `PDEBase.Control.Verification`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `eq_neg_of_add_eq_zero_right`, `map_add`, `map_zero`, `neg_eq_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (10): `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `HasFDerivAt.add`, `HasFDerivAt.add_const`, `IsLocalMin.hasFDerivAt_eq_zero`, `LinearIsometryEquiv.injective`, `hasGradientAt_iff_hasFDerivAt`, `inner_neg_right`, `real_inner_comm`, `toDual_gradient`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (2): `Filter.Eventually.of_forall`, `le_of_not_gt`

The proof also uses 163 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
