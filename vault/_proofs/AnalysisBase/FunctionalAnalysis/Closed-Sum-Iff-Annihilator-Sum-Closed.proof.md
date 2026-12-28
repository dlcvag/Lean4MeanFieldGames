---
note: "Closed-Sum-Iff-Annihilator-Sum-Closed"
lean_digest: "sha256:d8611136597feceec2851e4575436fadd75e22a354ed2580cb8322fab6423596"
---

<!-- generated:start -->
# Proof of Closedness of a Sum of Closed Subspaces via Annihilators

The record of the Lean proof of [[Closed-Sum-Iff-Annihilator-Sum-Closed]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.closed_sum_iff_annihilator_sum_closed`, in `AnalysisBase.FunctionalAnalysis.Annihilators`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Annihilator-Sum-Intersection]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (57): `Finset.sum_range_succ`, `LinearMap.isLinear`, `Submodule.add_mem`, `Submodule.add_mem_sup`, `Submodule.mem_sup_left`, `Submodule.mem_sup_right`, `Submodule.smul_mem`, `Submodule.sub_mem`, `Submodule.sub_mem_sup`, `Submodule.zero_mem`, `abs_inv`, `abs_le`, `abs_mul`, `add_comm`, `add_le_add`, `add_pos'`, `add_zero`, `div_mul_cancel₀`, `div_one`, `div_pos`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `le_abs_self`, `le_add_of_nonneg_right`, `map_add`, `map_neg`, `map_sub`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_succ'`, `pow_zero`, `smul_add`, `smul_eq_mul`, `smul_smul`, `smul_sub`, `sub_add`, `sub_add_add_cancel`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_le_one`
- Mathlib.Analysis (28): `ContinuousLinearMap.exists_preimage_norm_le`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.closure`, `Convex.is_linear_image`, `Prod.norm_def`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Submodule.convex`, `Summable.of_norm`, `abs_norm`, `convex_closedBall`, `dist_eq_norm`, `dist_zero_right`, `exists_extension_norm_eq`, `geometric_hahn_banach_closed_point`, `norm_add_le`, `norm_inv`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_zero`, `summable_geometric_of_lt_one`, `tendsto_iff_norm_sub_tendsto_zero`, `tendsto_pow_atTop_nhds_zero_of_lt_one`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (4): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.mem_sup`, `Submodule.orthogonalBilin_sup`, `Submodule.orthogonalBilin_sup_orthogonalBilin_le_orthogonalBilin_inf`
- Mathlib.Logic (2): `Function.iterate_succ'`, `Function.iterate_succ_apply'`
- Mathlib.Order (13): `Filter.Tendsto.comp`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `le_antisymm`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_irrefl`, `max_le_iff`, `ne_of_gt`
- Mathlib.Topology (25): `Continuous.tendsto`, `ContinuousLinearMap.map_add`, `Filter.Tendsto.mul`, `Filter.Tendsto.sub`, `HasSum.tendsto_sum_nat`, `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `Metric.mem_closedBall`, `Metric.mem_closedBall_self`, `Metric.mem_closure_iff`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `Summable.hasSum`, `Summable.mul_right`, `Summable.of_nonneg_of_le`, `dist_comm`, `dist_self`, `isClosed_biInter`, `isClosed_closure`, `isClosed_singleton`, `squeeze_zero`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 429 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
