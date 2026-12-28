---
note: "Maximal-Monotone-Dense-Closed-Resolvent"
lean_digest: "sha256:522b1564cf4ed81afbb4d51abe5fef426e917f80fb071f76a32fd29ce3855f11"
---

<!-- generated:start -->
# Proof of Density, closedness, and resolvent of a maximal monotone linear operator

The record of the Lean proof of [[Maximal-Monotone-Dense-Closed-Resolvent]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.IsMaximalMonotoneLinear.dense_isClosed_and_resolvent`, in `AnalysisBase.Monotone.MaximalMonotoneLinear`

## Prerequisites

### Used in the statement

- [[Monotone-Linear-Operator]]
- [[Maximal-Monotone-Linear-Operator]]
- [[Monotone-Resolvent]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `LinearEquiv.apply_symm_apply`, `LinearEquiv.symm_apply_apply`, `Submodule.eq_bot_iff`, `ZeroMemClass.coe_zero`, `abs_lt`, `abs_nonneg`, `add_left_cancel`, `add_sub_cancel`, `add_zero`, `div_lt_iff₀`, `div_mul_cancel₀`, `div_one`, `div_pos`, `exists_pow_lt_of_lt_one`, `le_add_of_nonneg_right`, `le_of_mul_le_mul_right`, `map_add`, `map_sub`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_pos`, `pow_succ`, `pow_zero`, `smul_smul`, `sq_eq_zero_iff`, `sq_nonneg`, `sub_eq_zero`, `sub_self`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (16): `ContinuousLinearMap.le_opNorm`, `LinearMap.mkContinuous_norm_le`, `Real.norm_eq_abs`, `Submodule.topologicalClosure_eq_top_iff`, `dist_eq_norm`, `inner_add_left`, `norm_eq_zero`, `norm_le_zero_iff`, `norm_nonneg`, `norm_smul`, `norm_zero`, `real_inner_comm`, `real_inner_le_norm`, `real_inner_self_eq_norm_mul_norm`, `real_inner_self_eq_norm_sq`, `real_inner_smul_left`
- Mathlib.Basic (1): `SetLike.mem_coe`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `eq_intCast`, `eq_natCast`
- Mathlib.LinearAlgebra (2): `LinearPMap.map_zero`, `LinearPMap.mem_graph_iff`
- Mathlib.Order (6): `LT.lt.le`, `LT.lt.ne'`, `eq_or_lt_of_le`, `le_antisymm`, `lt_of_not_ge`, `ne_of_gt`
- Mathlib.Topology (10): `Continuous.add`, `Continuous.comp`, `ContinuousLinearMap.ext`, `ContractingWith.fixedPoint_isFixedPt`, `LinearPMap.IsClosed.eq_1`, `Submodule.dense_iff_topologicalClosure_eq_top`, `continuous_fst`, `continuous_snd`, `isClosed_eq`, `lipschitzWith_iff_dist_le_mul`

The proof also uses 374 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
