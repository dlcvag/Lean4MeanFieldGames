---
note: "Strongly-Monotone-Inverse-Lipschitz"
lean_digest: "sha256:6719eb03c966d0ea17d10ca10e1aed4922d72f83312b8cc4f986f0a43e35d052"
---

<!-- generated:start -->
# Proof of Lipschitz inverse of a strongly monotone operator

The record of the Lean proof of [[Strongly-Monotone-Inverse-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz`, in `AnalysisBase.Monotone.BrowderMinty`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add`, `div_lt_one`, `div_one`, `div_pos`, `even_two_mul`, `le_add_of_nonneg_right`, `le_inv_mul_iff₀`, `le_of_mul_le_mul_right`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pow`, `nonpos_of_mul_nonpos_right`, `one_mul`, `one_ne_zero`, `pow_pos`, `smul_eq_zero`, `sq_le_sq`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_cancel`, `sub_zero`
- Mathlib.Analysis (16): `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_one`, `Real.sqrt_sq`, `dist_eq_norm`, `inner_smul_right`, `norm_le_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_sub_sq_real`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`
- Mathlib.Basic (2): `Mathlib.Meta.Positivity.nnreal_coe_pos`, `NNReal.coe_inv`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (7): `LE.le.trans_eq`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`
- Mathlib.Topology (3): `ContractingWith.fixedPoint_isFixedPt`, `LipschitzWith.dist_le_mul`, `lipschitzWith_iff_dist_le_mul`

The proof also uses 289 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
