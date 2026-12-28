---
note: "Closed-Range-Theorem"
lean_digest: "sha256:bb8878dd98bc83e2c565161c1ea9f48d0e15c83719655c1bb4b4d6fbd555e9c2"
---

<!-- generated:start -->
# Proof of Closed Range Theorem for Bounded Linear Operators

The record of the Lean proof of [[Closed-Range-Theorem]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.closed_range_theorem`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (46): `Finset.sum_range_succ`, `LinearMap.isLinear`, `LinearMap.mem_ker`, `LinearMap.mem_range`, `LinearMap.surjective_rangeRestrict`, `Submodule.ext`, `Submodule.smul_mem`, `Submodule.zero_mem`, `abs_inv`, `abs_le`, `abs_mul`, `div_mul_cancel₀`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `le_abs_self`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_succ'`, `pow_zero`, `smul_eq_mul`, `smul_smul`, `smul_sub`, `sub_add`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_apply`, `zero_le_one`
- Mathlib.Analysis (25): `ContinuousLinearMap.exists_preimage_norm_le`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.closure`, `Convex.is_linear_image`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Submodule.convex`, `Summable.of_norm`, `abs_norm`, `convex_closedBall`, `dist_eq_norm`, `dist_zero_right`, `exists_extension_norm_eq`, `geometric_hahn_banach_closed_point`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_zero`, `summable_geometric_of_lt_one`, `tendsto_iff_norm_sub_tendsto_zero`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.mem_orthogonalBilin`
- Mathlib.Logic (2): `Function.iterate_succ'`, `Function.iterate_succ_apply'`
- Mathlib.Order (10): `Filter.Tendsto.comp`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_irrefl`, `ne_of_gt`
- Mathlib.Topology (28): `Continuous.tendsto`, `ContinuousLinearMap.coe_coe`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_iff`, `ContinuousLinearMap.map_add`, `ContinuousLinearMap.precomp_apply`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `HasSum.tendsto_sum_nat`, `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `Summable.hasSum`, `Summable.mul_right`, `Summable.of_nonneg_of_le`, `dist_comm`, `dist_self`, `isClosed_biInter`, `isClosed_closure`, `isClosed_singleton`, `squeeze_zero`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 400 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
