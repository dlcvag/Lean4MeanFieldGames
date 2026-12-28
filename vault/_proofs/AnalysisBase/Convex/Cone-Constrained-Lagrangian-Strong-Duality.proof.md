---
note: "Cone-Constrained-Lagrangian-Strong-Duality"
lean_digest: "sha256:123e64b5ea18db026e1803ebdf54b366dfdeb81f3241007ba31aabff5239c8b0"
---

<!-- generated:start -->
# Proof of Strong Lagrangian duality for cone-constrained convex optimization

The record of the Lean proof of [[Cone-Constrained-Lagrangian-Strong-Duality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.cone_constrained_lagrangian_strong_duality`, in `AnalysisBase.Convex.PerturbationLagrangian`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (45): `abs_neg`, `abs_of_pos`, `add_div`, `add_mul`, `add_pos'`, `add_sub_cancel_left`, `add_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `lt_add_one`, `map_add`, `map_neg`, `map_zero`, `mul_add`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_pos`, `neg_zero`, `one_mul`, `one_smul`, `pos_of_mul_pos_left`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (6): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `dist_eq_norm`, `dist_zero_right`, `geometric_hahn_banach_closed_point`, `geometric_hahn_banach_point_open`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (10): `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (27): `Filter.mem_of_superset`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `eq_or_lt_of_le`, `iInf_congr_Prop`, `iInf_lt_iff`, `iInf₂_le`, `iSup₂_le`, `le_antisymm`, `le_bot_iff`, `le_iInf₂`, `le_iSup₂_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_bot_of_le_ne_bot`, `not_le_of_gt`, `not_lt_bot`, `top_le_iff`
- Mathlib.Topology (13): `Continuous.continuousAt`, `Continuous.prodMk`, `Ici_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 387 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
