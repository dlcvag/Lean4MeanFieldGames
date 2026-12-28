---
note: "Relative-Entropy-Pointwise-Basic-Bounds"
lean_digest: "sha256:fcc84f027fc4574fcb942b049d5753c1e1b5bc35cec783b9c94a76120084c5c1"
---

<!-- generated:start -->
# Proof of Nonnegativity, Hellinger bound and linear lower bound for the pointwise relative entropy

The record of the Lean proof of [[Relative-Entropy-Pointwise-Basic-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.FokkerPlanck.relEnt_nonneg`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`
- `PDEBase.FokkerPlanck.sq_sqrt_sub_le_relEnt`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`
- `PDEBase.FokkerPlanck.quarter_le_relEnt_of_gt_four_mul`, in `PDEBase.FokkerPlanck.RelativeEntropyPointwise`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `div_one`, `div_pos`, `lt_div_iff₀`, `mul_div_cancel_left₀`, `mul_lt_mul_of_pos_left`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_le_pow_left₀`, `pow_lt_pow_left₀`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (10): `Real.exp_nat_mul`, `Real.exp_one_lt_d9`, `Real.exp_pos`, `Real.log_exp`, `Real.log_lt_log`, `Real.log_pow`, `Real.sq_sqrt`, `Real.sqrt_mul`, `Real.sqrt_pos`, `Real.sqrt_pos_of_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.InformationTheory (1): `InformationTheory.klFun_nonneg`
- Mathlib.Order (8): `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 260 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
