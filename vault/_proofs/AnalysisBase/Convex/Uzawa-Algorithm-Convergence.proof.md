---
note: "Uzawa-Algorithm-Convergence"
lean_digest: "sha256:fa4034fc27a492ef7c34cd2b4d84df905b6bc42aac3fad17b9c3e01b2e86b421"
---

<!-- generated:start -->
# Proof of Strong Convergence of Uzawa's Algorithm

The record of the Lean proof of [[Uzawa-Algorithm-Convergence]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.uzawa_tendsto`, in `AnalysisBase.Convex.Uzawa`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Strongly-Monotone-Gateaux-Strict-Convex-Coercive]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `abs_of_pos`, `add_nonpos`, `add_zero`, `le_div_iff₀`, `le_inv_mul_iff₀`, `le_of_mul_le_mul_right`, `map_neg`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_pow`, `neg_sub`, `neg_zero`, `pow_le_pow_left₀`, `sq_nonneg`, `sub_add_cancel`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (19): `HasDerivAt.tendsto_slope_zero_right`, `RCLike.conj_to_real`, `Real.continuous_sqrt`, `Real.norm_eq_abs`, `Real.sqrt_sq`, `Real.sqrt_zero`, `inner_neg_right`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `norm_add_sq_real`, `norm_eq_iInf_iff_real_inner_le_zero`, `norm_nonneg`, `norm_smul`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`, `tendsto_zero_iff_norm_tendsto_zero`
- Mathlib.Data (6): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.LinearAlgebra (1): `slope_def_field`
- Mathlib.Order (13): `Filter.Tendsto.comp`, `Filter.mem_of_superset`, `Filter.tendsto_add_atTop_iff_nat`, `LT.lt.le`, `antitone_nat_of_succ_le`, `ciInf_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_ciInf`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`
- Mathlib.Topology (9): `Continuous.tendsto`, `Filter.Tendsto.add_const`, `Filter.Tendsto.div_const`, `Filter.Tendsto.sub`, `Ioo_mem_nhdsGT`, `ge_of_tendsto`, `tendsto_atTop_ciInf`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 297 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
