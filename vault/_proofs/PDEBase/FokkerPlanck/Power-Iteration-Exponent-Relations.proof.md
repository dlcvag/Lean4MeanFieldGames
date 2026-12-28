---
note: "Power-Iteration-Exponent-Relations"
lean_digest: "sha256:022e6a2b285f83deee7a441a8701c5c663067b21eb7075875c20da41bc466466"
---

<!-- generated:start -->
# Proof of Exponent relations of the Fokker–Planck power iteration

The record of the Lean proof of [[Power-Iteration-Exponent-Relations]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.powerIteration_kappa_eq`, in `PDEBase.FokkerPlanck.PowerIteration`
- `PDEBase.FokkerPlanck.powerIteration_kappa_bounds`, in `PDEBase.FokkerPlanck.PowerIteration`
- `PDEBase.FokkerPlanck.powerIteration_exponents_valid`, in `PDEBase.FokkerPlanck.PowerIteration`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (22): `add_pos'`, `div_lt_div_iff₀`, `div_lt_one`, `div_one`, `div_pos`, `div_zero`, `eq_div_of_mul_eq`, `lt_div_iff₀`, `mul_ne_zero`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_mul_cancel`, `one_div_one_div`, `one_lt_div`, `one_lt_mul_of_lt_of_le`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 233 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
