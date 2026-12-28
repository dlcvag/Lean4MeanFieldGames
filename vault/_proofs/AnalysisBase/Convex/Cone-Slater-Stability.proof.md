---
note: "Cone-Slater-Stability"
lean_digest: "sha256:fc121f0d83ce5e1c567f9a1d1bf9158637d65863eb93f0e69b41d89a1ef39e51"
---

<!-- generated:start -->
# Proof of Slater's condition implies stability of cone-constrained programs

The record of the Lean proof of [[Cone-Slater-Stability]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.coneValueFunction_proper_convex_supported_of_slater`, in `AnalysisBase.Convex.ConeConstraints`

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

- Mathlib.Algebra (41): `Submodule.add_mem`, `abs_neg`, `abs_of_pos`, `add_div`, `add_neg_cancel`, `add_pos_of_nonneg_of_pos`, `add_smul`, `add_zero`, `div_le_iff₀`, `div_lt_iff₀`, `div_nonneg`, `div_pos`, `div_self`, `half_pos`, `inv_mul_cancel₀`, `inv_pos`, `lt_add_of_pos_right`, `lt_add_one`, `map_add`, `map_zero`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_mul`, `one_smul`, `pos_of_mul_pos_left`, `smul_apply`, `smul_eq_mul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`, `zero_add`, `zero_lt_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (7): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `Real.norm_eq_abs`, `dist_zero_right`, `geometric_hahn_banach_point_open`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (1): `eq_or_ne`
- Mathlib.Data (13): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_lt_coe_iff`, `EReal.coe_lt_top`, `EReal.coe_ne_bot`, `EReal.coe_ne_top`, `EReal.coe_toReal`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.Geometry (1): `PointedCone.smul_mem`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (18): `Filter.mem_of_superset`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `eq_or_lt_of_le`, `iInf_congr_Prop`, `iInf_lt_iff`, `iInf₂_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_top`, `lt_of_le_of_lt`, `lt_of_not_ge`, `not_le_of_gt`, `not_lt_bot`
- Mathlib.Topology (15): `Continuous.continuousAt`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.preimage_mem_nhds`, `Ici_mem_nhds`, `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_nhds_iff`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `prod_mem_nhds`

The proof also uses 374 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
