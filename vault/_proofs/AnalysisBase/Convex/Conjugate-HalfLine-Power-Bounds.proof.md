---
note: "Conjugate-HalfLine-Power-Bounds"
lean_digest: "sha256:2392c60dced4febc1d69bec5744c48ac2d3c97b93487503401f3c27da6db377c"
---

<!-- generated:start -->
# Proof of Positive-part power bounds for a half-line conjugate

The record of the Lean proof of [[Conjugate-HalfLine-Power-Bounds]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_halfLine_power_bounds`, in `AnalysisBase.Convex.PowerConjugate`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Conjugate-Power-Bounds]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `abs_nonneg`, `abs_of_nonneg`, `div_pos`, `le_abs_self`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_neg_of_pos`, `neg_nonpos`, `smul_apply`, `sub_le_sub_right`, `sub_zero`, `zero_add`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (4): `ContinuousLinearMap.norm_id`, `Real.zero_rpow`, `norm_smul`, `norm_zero`
- Mathlib.Data (4): `EReal.coe_le_coe_iff`, `EReal.sub_top`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (11): `LT.lt.le`, `iSup_le`, `iSup_mono`, `le_antisymm`, `le_iSup`, `le_of_lt`, `le_rfl`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`

The proof also uses 193 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
