---
note: "Distance-Duality"
lean_digest: "sha256:eb103d67ecac389d2c2cd65655ff60878bad431f5048338ff013d04a940a7e12"
---

<!-- generated:start -->
# Proof of The dual formula for distance

The record of the Lean proof of [[Distance-Duality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.distance_dual_max`, in `AnalysisBase.Convex.Calculus`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Right.add_pos_of_nonneg_of_pos`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `add_pos_of_nonneg_of_pos`, `div_lt_iff₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_pos`, `le_abs_self`, `le_div_iff₀`, `lt_add_of_pos_right`, `map_add`, `map_sub`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_one`, `neg_apply`, `neg_lt_neg_iff`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_apply`
- Mathlib.Analysis (13): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Real.norm_eq_abs`, `convex_ball`, `dist_eq_norm`, `dist_self_add_left`, `dist_self_add_right`, `dist_sub_eq_dist_add_left`, `geometric_hahn_banach_open`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_zero`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (8): `EReal.coe_le_coe_iff`, `EReal.coe_ne_bot`, `EReal.coe_sub`, `EReal.sub_le_sub`, `EReal.sub_top`, `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_left`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (17): `Eq.le`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `bot_le`, `eq_or_lt_of_le`, `iSup_le`, `le_antisymm`, `le_iSup_of_le`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_of_not_ge`, `ne_bot_of_le_ne_bot`, `ne_of_gt`, `not_le_of_gt`
- Mathlib.Topology (7): `Metric.infDist_le_dist_of_mem`, `Metric.infDist_nonneg`, `Metric.isOpen_ball`, `Metric.le_infDist`, `Metric.mem_ball`, `Metric.mem_ball_self`, `dist_comm`

The proof also uses 317 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
