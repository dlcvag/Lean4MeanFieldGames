---
note: "Discounted-Lagrangian-Value-Bounds"
lean_digest: "sha256:61e862f25837bd1de5c998129c8dec6210d310e574266801af5480012c656f2e"
---

<!-- generated:start -->
# Proof of The discounted Lagrangian value function is a genuine infimum with explicit bounds

The record of the Lean proof of [[Discounted-Lagrangian-Value-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Control.discountedLagrangianAdmissible_zero`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianAction_ge`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianValue_bddBelow`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianValue_le_action`, in `PDEBase.Control.DiscountedLagrangianValue`
- `PDEBase.Control.discountedLagrangianValue_bounds`, in `PDEBase.Control.DiscountedLagrangianValue`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]
- [[Velocity-Path]]
- [[Discounted-Lagrangian-Value]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `add_zero`, `div_eq_mul_inv`, `div_le_div_of_nonneg_right`, `inv_neg`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_neg`, `neg_eq_zero`, `neg_lt_zero`, `neg_mul`, `neg_neg`, `neg_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (4): `Real.exp_pos`, `Real.exp_zero`, `integrableOn_exp_mul_Ioi`, `integral_exp_mul_Ioi`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (8): `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mul_const`, `MeasureTheory.setIntegral_mono_on`, `intervalIntegrable_const`, `intervalIntegral.integral_zero`, `measurableSet_Ioi`
- Mathlib.Order (5): `LE.le.trans`, `LT.lt.le`, `csInf_le`, `le_csInf`, `le_of_not_gt`

The proof also uses 214 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
