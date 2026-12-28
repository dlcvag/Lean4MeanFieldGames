---
note: "Relative-Entropy-Pointwise-Bounds"
lean_digest: "sha256:ecf3cb7fbcb2d68529880f0daa7c99816b068fda36466e5da71a7fb127de0e09"
---

<!-- generated:start -->
# Proof of Unilateral product bound for the pointwise relative entropy

The record of the Lean proof of [[Relative-Entropy-Pointwise-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_right`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`
- `PDEBase.FokkerPlanck.abs_mul_diff_le_relEnt_left`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `add_nonneg`, `add_pos'`, `add_zero`, `div_one`, `div_pos`, `lt_div_iff₀`, `mul_div_cancel_left₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `pow_lt_pow_left₀`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (12): `Real.exp_nat_mul`, `Real.exp_one_lt_d9`, `Real.exp_pos`, `Real.log_exp`, `Real.log_lt_log`, `Real.log_pow`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.InformationTheory (1): `InformationTheory.klFun_nonneg`
- Mathlib.Order (9): `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 301 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
