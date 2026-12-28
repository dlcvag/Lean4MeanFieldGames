---
note: "Perturbation-Supported"
lean_digest: "sha256:177f5eaa3da7707e4db5e6e1e375014211583dc2f69dacb7a41f7cf9f4374452"
---

<!-- generated:start -->
# Proof of The perturbation function is supported

The record of the Lean proof of [[Perturbation-Supported]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.perturbation_proper_convex_supported`, in `AnalysisBase.Convex.FenchelRockafellar`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `abs_neg`, `abs_of_pos`, `add_div`, `add_le_add`, `add_neg_cancel`, `add_pos_of_nonneg_of_pos`, `add_smul`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_nonneg`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `lt_add_of_pos_right`, `lt_add_one`, `map_add`, `map_zero`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_mul`, `one_smul`, `pos_of_mul_pos_left`, `smul_add`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (8): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `Real.norm_eq_abs`, `dist_self_add_left`, `dist_zero_right`, `geometric_hahn_banach_point_open`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (12): `EReal.add_top_of_ne_bot`, `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `EReal.top_add_of_ne_bot`, `Nat.cast_one`, `Nat.cast_zero`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (21): `Filter.Tendsto.eventually`, `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `eq_or_lt_of_le`, `iInf_le`, `iInf_lt_iff`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_le_of_lt`, `lt_of_not_ge`, `not_le_of_gt`, `not_lt_bot`, `not_top_lt`, `top_le_iff`
- Mathlib.Topology (14): `Continuous.continuousAt`, `Continuous.prodMk`, `Ici_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `eventually_lt_nhds`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 355 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
