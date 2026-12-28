---
note: "Infimal-Convolution-Subgradient"
lean_digest: "sha256:ba89200ee45967b2255cc4041eb6a00c74195d626686a4470dd45cf680255146"
---

<!-- generated:start -->
# Proof of Subgradients of an infimal convolution

The record of the Lean proof of [[Infimal-Convolution-Subgradient]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.infConvolution_subgradient_at_minimizer`, in `AnalysisBase.Convex.Calculus`

## Prerequisites

### Used in the statement

- [[Infimal-Convolution]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_le_add`, `add_zero`, `map_add`, `neg_eq_zero`, `neg_zero`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (8): `EReal.add_top_of_ne_bot`, `EReal.coe_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.top_add_of_ne_bot`, `Nat.cast_zero`
- Mathlib.Order (6): `LE.le.trans`, `LT.lt.ne`, `iInf_le`, `le_iInf`, `le_of_not_gt`, `le_top`

The proof also uses 143 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
