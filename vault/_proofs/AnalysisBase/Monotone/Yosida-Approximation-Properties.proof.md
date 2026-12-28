---
note: "Yosida-Approximation-Properties"
lean_digest: "sha256:1ddc8c85e050ea679e67996856644f98da09b94bd6b30c770883767fcd4cf85d"
---

<!-- generated:start -->
# Proof of Properties of the Yosida approximation

The record of the Lean proof of [[Yosida-Approximation-Properties]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.IsMaximalMonotoneLinear.yosidaApprox_properties`, in `AnalysisBase.Monotone.MaximalMonotoneLinear`

## Prerequisites

### Used in the statement

- [[Monotone-Linear-Operator]]
- [[Maximal-Monotone-Linear-Operator]]
- [[Monotone-Resolvent]]
- [[Yosida-Approximation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Maximal-Monotone-Dense-Closed-Resolvent]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Right.add_pos_of_nonneg_of_pos`, `abs_of_pos`, `add_sub_cancel`, `add_zero`, `div_mul_cancel₀`, `div_pos`, `inv_smul_smul₀`, `le_add_of_nonneg_right`, `le_inv_mul_iff₀`, `le_of_mul_le_mul_right`, `map_sub`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `mul_nonneg`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_smul`, `one_zsmul`, `smul_inv_smul₀`, `smul_smul`, `sq_nonneg`, `sub_add_cancel`, `zero_add`
- Mathlib.Analysis (11): `ContinuousLinearMap.le_opNorm`, `Real.norm_eq_abs`, `dist_eq_norm`, `inner_add_right`, `norm_add₃_le`, `norm_nonneg`, `norm_smul`, `norm_sub_rev`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_right`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (2): `LinearPMap.map_smul`, `LinearPMap.map_sub`
- Mathlib.Order (10): `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (4): `Ioo_mem_nhdsGT`, `Metric.dense_iff`, `Metric.tendsto_nhds`, `self_mem_nhdsWithin`

The proof also uses 255 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
