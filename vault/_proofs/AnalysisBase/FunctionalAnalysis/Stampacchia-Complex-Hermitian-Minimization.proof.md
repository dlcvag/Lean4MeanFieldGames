---
note: "Stampacchia-Complex-Hermitian-Minimization"
lean_digest: "sha256:65fa95a8472903557565de890576b45db192d2d8faba4b25f42658cfa24eacc2"
---

<!-- generated:start -->
# Proof of Hermitian minimization in the complex Stampacchia theorem

The record of the Lean proof of [[Stampacchia-Complex-Hermitian-Minimization]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.complex_stampacchia_iff_eq_iInf`, in `AnalysisBase.FunctionalAnalysis.ComplexStampacchia`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Stampacchia-Complex]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (33): `AddHom.mk.congr_simp`, `Even.pow_nonneg`, `LinearMap.ext`, `LinearMap.mk.congr_simp`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Real.ringHom_apply`, `add_apply`, `add_sub_cancel`, `div_one`, `div_pos`, `even_two_mul`, `le_abs_self`, `le_div_iff₀`, `map_add`, `map_zero`, `mul_neg`, `mul_neg_of_pos_of_neg`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `one_ne_zero`, `smul_apply`, `sq_nonneg`, `sq_pos_of_pos`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (6): `Complex.abs_re_le_norm`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.le_opNorm₂`, `RCLike.real_smul_eq_coe_smul`, `Real.norm_eq_abs`, `norm_pos_iff`
- Mathlib.Basic (3): `Complex.conj_ofReal`, `Complex.conj_re`, `Complex.mul_re`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (12): `LE.le.trans`, `LT.lt.le`, `LT.lt.trans_le`, `ciInf_le`, `le_antisymm`, `le_ciInf`, `le_of_not_gt`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`

The proof also uses 410 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
