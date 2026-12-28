---
note: "Stampacchia"
lean_digest: "sha256:6e8d93c047dddfb939db5b1b88622d8c42e35100abd3e393bd2511510e0d6fe4"
---

<!-- generated:start -->
# Proof of Stampacchia's theorem

The record of the Lean proof of [[Stampacchia]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.existsUnique_stampacchia`, in `AnalysisBase.Monotone.Stampacchia`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (44): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_of_nonneg`, `abs_of_pos`, `add_le_add`, `add_nonpos`, `add_zero`, `conj_trivial`, `div_lt_one`, `div_one`, `div_pos`, `even_two_mul`, `le_add_of_nonneg_right`, `le_of_mul_le_mul_right`, `map_add`, `map_sub`, `map_zero`, `mul_assoc`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `mul_pow`, `mul_self_eq_zero`, `neg_eq_zero`, `neg_zero`, `nonneg_of_mul_nonneg_right`, `one_mul`, `one_ne_zero`, `pow_pos`, `sq`, `sq_le_sq`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_sub_cancel`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (25): `ContinuousLinearMap.le_opNorm`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.norm_map`, `Real.norm_eq_abs`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_nonneg`, `Real.sqrt_one`, `Real.sqrt_sq`, `dist_eq_norm`, `exists_norm_eq_iInf_of_complete_convex`, `inner_neg_left`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_eq_zero`, `norm_nonneg`, `norm_smul`, `norm_sub_sq_real`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Nonempty.to_subtype`, `eq_intCast`, `eq_natCast`
- Mathlib.Order (8): `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`
- Mathlib.Topology (4): `ContractingWith.fixedPoint_isFixedPt`, `IsClosed.isComplete`, `Subtype.dist_eq`, `lipschitzWith_iff_dist_le_mul`

The proof also uses 346 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
