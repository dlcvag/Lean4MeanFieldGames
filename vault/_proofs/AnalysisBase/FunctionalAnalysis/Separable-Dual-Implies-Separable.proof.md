---
note: "Separable-Dual-Implies-Separable"
lean_digest: "sha256:618ff537524e0041430deed33d2372fcc34a35857bc26e2ee4f401fa0646ea33"
---

<!-- generated:start -->
# Proof of Separability of the Dual Implies Separability

The record of the Lean proof of [[Separable-Dual-Implies-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.separableSpace_of_strongDual_separableSpace`, in `AnalysisBase.FunctionalAnalysis.Separability`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Submodule.smul_mem`, `Submodule.zero_mem`, `abs_inv`, `div_mul_cancel₀`, `div_pos`, `inv_mul_cancel₀`, `le_inv_mul_iff₀'`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `one_div`, `smul_eq_mul`, `sub_apply`, `sub_zero`, `zero_apply`
- Mathlib.Analysis (14): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Real.norm_eq_abs`, `Submodule.convex`, `abs_norm`, `dist_eq_norm`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_le_insert'`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_range`, `Set.ext`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Submodule.subset_span`
- Mathlib.Order (7): `LT.lt.le`, `le_of_lt`, `le_refl`, `lt_irrefl`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`, `not_le`
- Mathlib.Topology (8): `Metric.mem_closure_range_iff`, `Set.Countable.isSeparable`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.span`, `TopologicalSpace.exists_dense_seq`, `TopologicalSpace.isSeparable_univ_iff`

The proof also uses 243 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
