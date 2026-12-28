---
note: "Lagrangian-Concave-And-Upper-Semicontinuous"
lean_digest: "sha256:324f1dad794ced669783b51263b0fcaa94c8d35498208389f146fc45671c1b46"
---

<!-- generated:start -->
# Proof of Concavity and upper semicontinuity of the Lagrangian in the dual variable

The record of the Lean proof of [[Lagrangian-Concave-And-Upper-Semicontinuous]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.lagrangian_concave_and_upperSemicontinuous`, in `AnalysisBase.Convex.Lagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Lagrangian-Of-Perturbed-Problem]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `add_apply`, `mul_nonneg_of_nonpos_of_nonpos`, `neg_eq_zero`, `neg_neg`, `one_mul`, `smul_apply`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (4): `NormedSpace.Dual.toWeakDual_continuous`, `convex_empty`, `convex_iInter`, `convex_univ`
- Mathlib.Data (15): `EReal.add_bot`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.neg_le_neg_iff`, `EReal.sub_top`, `EReal.top_add_of_ne_bot`, `Nat.cast_zero`, `Set.ext`, `Set.mem_empty_iff_false`
- Mathlib.Order (7): `iInf_le`, `iSup_le`, `le_antisymm`, `le_iInf`, `le_iSup`, `le_of_not_gt`, `not_le_of_gt`
- Mathlib.Topology (8): `Continuous.sub`, `Continuous.upperSemicontinuous`, `EReal.continuous_coe_iff`, `UpperSemicontinuous.comp`, `WeakDual.eval_continuous`, `continuous_const`, `upperSemicontinuous_const`, `upperSemicontinuous_iInf`

The proof also uses 190 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
