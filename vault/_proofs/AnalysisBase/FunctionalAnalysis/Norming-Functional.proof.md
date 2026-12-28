---
note: "Norming-Functional"
lean_digest: "sha256:c819b5b7cd212f3bfef0b7eaa7c3bfb2d1b7120308d0f06fba367f7766614be6"
---

<!-- generated:start -->
# Proof of Existence of a norming continuous linear functional

The record of the Lean proof of [[Norming-Functional]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_dual_norm_eq_and_apply_eq_norm_sq`, in `AnalysisBase.FunctionalAnalysis.HahnBanachBasics`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `Even.pow_nonneg`, `Real.ringHom_apply`, `even_two_mul`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos_of_neg_of_neg`, `smul_apply`, `sq`, `zero_smul`
- Mathlib.Analysis (6): `ContinuousLinearMap.le_opNorm`, `Real.norm_of_nonneg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_zero`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.Order (2): `le_antisymm`, `lt_of_le_of_ne`

The proof also uses 191 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
