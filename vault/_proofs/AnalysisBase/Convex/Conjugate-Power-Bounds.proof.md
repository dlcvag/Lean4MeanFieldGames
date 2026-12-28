---
note: "Conjugate-Power-Bounds"
lean_digest: "sha256:0a4ddd7868f6bcb97385717a9fca922df43b515f334c19ba3e97f600c22d3f22"
---

<!-- generated:start -->
# Proof of Uniform power bounds for conjugates

The record of the Lean proof of [[Conjugate-Power-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_power_bounds`, in `AnalysisBase.Convex.PowerConjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Norm-Rpow]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Right.add_pos_of_nonneg_of_pos`, `add_pos'`, `div_lt_iff₀`, `div_one`, `div_pos`, `inv_inv`, `inv_le_inv₀`, `inv_nonneg`, `inv_pos`, `inv_pos_of_pos`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_apply`, `sub_pos_of_lt`
- Mathlib.Analysis (6): `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `norm_nonneg`, `norm_smul`
- Mathlib.Data (6): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.exists_between_coe_real`, `EReal.sub_le_sub`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (13): `LE.le.trans`, `LT.lt.le`, `iSup_le`, `iSup_mono`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_rfl`, `le_trans`, `lt_iSup_iff`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 268 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
