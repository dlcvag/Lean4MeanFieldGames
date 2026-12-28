---
note: "GPSM15-Remark-Threshold"
lean_digest: "sha256:0e04e34cb667a312db1bfbe34b60f7351da0ccd3603e8d33f07774fb6fb07d85"
---

<!-- generated:start -->
# Proof of The threshold exceeds 2/(d-2)

The record of the Lean proof of [[GPSM15-Remark-Threshold]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `SubquadraticMFGParameters.Theorems.two_div_lt_threshold`, in `Papers.GomesPimentelSanchezMorgado2015.ParameterLemma`

## Prerequisites

### Used in the statement

- [[GPSM15-Threshold]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (13): `div_eq_div_iff`, `div_pos`, `div_sub_div`, `mul_ne_zero`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_ne_zero`, `pow_pos`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_pos`, `two_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (2): `LT.lt.ne'`, `lt_of_not_ge`

The proof also uses 174 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
