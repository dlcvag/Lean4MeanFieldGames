---
note: "Inner-Norm-Rpow-Smul-Sub-Lower-Bound"
lean_digest: "sha256:1f3ec1c4a1a54882abffe6caa63922a1d1128bccc0d47d961b45521bde70cccb"
---

<!-- generated:start -->
# Proof of A lower bound for the shifted gamma-power pairing

The record of the Lean proof of [[Inner-Norm-Rpow-Smul-Sub-Lower-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.inner_norm_rpow_smul_sub_lower_bound`, in `AnalysisBase.Convex.GammaPower`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Norm-Norm-Rpow-Smul]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_nonneg`, `div_nonneg`, `div_one`, `div_pos`, `mul_assoc`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (14): `Real.div_rpow`, `Real.mul_rpow`, `Real.rpow_add_one'`, `Real.rpow_inv_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_pos_of_pos`, `Real.young_inequality_of_nonneg`, `inner_sub_left`, `inner_sub_right`, `norm_nonneg`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`, `real_inner_smul_left`
- Mathlib.Basic (4): `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.sub_one_mul_conj`, `Real.HolderConjugate.symm`, `Real.HolderTriple.pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `ne_of_gt`

The proof also uses 221 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
