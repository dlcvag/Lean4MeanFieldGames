---
note: "Conjugate-Sum"
lean_digest: "sha256:346eea7bf84feabc694f315b29058d968702b5e5ef3baf87d9d1722ad4e690e7"
---

<!-- generated:start -->
# Proof of The conjugate of a sum

The record of the Lean proof of [[Conjugate-Sum]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.conjugate_sum_attained`, in `AnalysisBase.Convex.Calculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Fenchel-Conjugate]]
- [[Infimal-Convolution]]
- [[Mathlib-Convex-On]]
- [[Proper-Function]]

### Used only in the proof

- [[Notation]]
- [[Subdifferential]]

## Theorems used in the proof

- [[Conjugate-Never-Minus-Infinity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `abs_neg`, `abs_of_pos`, `add_div`, `add_le_add`, `add_neg_cancel`, `add_pos_of_nonneg_of_pos`, `add_smul`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_nonneg`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `lt_add_of_pos_right`, `lt_add_one`, `map_add`, `map_zero`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `one_mul`, `one_smul`, `pos_of_mul_pos_left`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (8): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `Real.norm_eq_abs`, `dist_self_add_left`, `dist_zero_right`, `geometric_hahn_banach_point_open`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (26): `EReal.add_eq_bot_iff`, `EReal.add_top_of_ne_bot`, `EReal.bot_add`, `EReal.coe_add`, `EReal.coe_add_top`, `EReal.coe_eq_coe_iff`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_neg`, `EReal.coe_sub`, `EReal.coe_toReal`, `EReal.neg_top`, `EReal.sub_le_sub`, `EReal.sub_top`, `EReal.toReal_coe`, `EReal.top_add_coe`, `EReal.top_add_of_ne_bot`, `EReal.top_sub`, `EReal.top_sub_coe`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (34): `Equiv.iSup_comp`, `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.not_ge`, `bot_le`, `eq_or_lt_of_le`, `iInf_le`, `iInf_lt_iff`, `iSup_bot`, `iSup_comm`, `iSup_le`, `le_antisymm`, `le_bot_iff`, `le_iInf`, `le_iSup`, `le_iSup_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_le_of_lt`, `lt_of_not_ge`, `ne_top_of_lt`, `not_le_of_gt`, `not_lt_bot`, `not_top_lt`, `top_le_iff`, `top_ne_bot`
- Mathlib.Topology (13): `Continuous.continuousAt`, `Continuous.prodMk`, `Ici_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `eventually_lt_nhds`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 383 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
