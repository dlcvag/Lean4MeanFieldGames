---
note: "Arrow-Hurwicz-Algorithm-Convergence"
lean_digest: "sha256:09541443294a184942a031e2096708685d18c813b39b8d148f5ab269a359303a"
---

<!-- generated:start -->
# Proof of Strong Convergence of the Arrow-Hurwicz Algorithm

The record of the Lean proof of [[Arrow-Hurwicz-Algorithm-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.arrow_hurwicz_tendsto`, in `AnalysisBase.Convex.Uzawa`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (39): `abs_of_pos`, `add_nonneg`, `add_nonpos`, `add_zero`, `div_nonneg`, `div_one`, `div_pos`, `le_div_iff₀`, `le_of_mul_le_mul_right`, `map_add`, `map_neg`, `map_sub`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `neg_eq_zero`, `neg_neg`, `neg_zero`, `one_mul`, `one_ne_zero`, `pow_le_pow_left₀`, `pow_pos`, `smul_add`, `smul_apply`, `sq_nonneg`, `sq_pos_of_pos`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_le_two`
- Mathlib.Analysis (25): `ContinuousLinearMap.adjoint_inner_left`, `ContinuousLinearMap.le_opNorm`, `RCLike.conj_to_real`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `Real.sqrt_zero`, `inner_add_left`, `inner_add_right`, `inner_neg_left`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_add_sq_real`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`, `real_inner_self_eq_norm_sq`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (12): `Filter.Tendsto.comp`, `Filter.tendsto_add_atTop_iff_nat`, `LT.lt.le`, `antitone_nat_of_succ_le`, `ciInf_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_ciInf`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (8): `Continuous.tendsto`, `ContinuousLinearMap.id_apply`, `Filter.Tendsto.add_const`, `Filter.Tendsto.div_const`, `Filter.Tendsto.sub`, `tendsto_atTop_ciInf`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 390 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
