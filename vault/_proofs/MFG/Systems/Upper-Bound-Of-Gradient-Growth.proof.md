---
note: "Upper-Bound-Of-Gradient-Growth"
lean_digest: "sha256:332d1c112815329343424fba9bdba7a8b6dc2841d252ee3ff6fcae909f9470bb"
---

<!-- generated:start -->
# Proof of Hamiltonian upper bound from gradient growth

The record of the Lean proof of [[Upper-Bound-Of-Gradient-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Systems.upper_bound_of_gradient_growth`, in `MFG.Systems.HamiltonianBounds`

## Prerequisites

### Used in the statement

- [[Mathlib-Has-Gradient-At]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `abs_of_nonneg`, `div_eq_mul_inv`, `div_le_div_of_nonneg_left`, `div_nonneg`, `div_one`, `div_pos`, `le_abs_self`, `mul_add`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `zero_smul`
- Mathlib.Analysis (21): `HasDerivAt.hasDerivWithinAt`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `HasGradientAt.hasFDerivAt`, `Real.div_rpow`, `Real.mul_rpow`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_inv_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.young_inequality_of_nonneg`, `Real.zero_rpow`, `hasDerivAt_id`, `norm_image_sub_le_of_norm_deriv_le_segment_01'`, `norm_inner_le_norm`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (3): `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.symm`, `Real.HolderTriple.pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (12): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 349 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
