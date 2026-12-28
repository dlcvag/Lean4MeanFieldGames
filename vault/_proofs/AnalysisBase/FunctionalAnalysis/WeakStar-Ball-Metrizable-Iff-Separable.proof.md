---
note: "WeakStar-Ball-Metrizable-Iff-Separable"
lean_digest: "sha256:bcd009c394cb545748e407b7210a056d40d6aa344bece69ead0518b4cd5420fd"
---

<!-- generated:start -->
# Proof of Metrizability of the Weak-* Unit Ball and Separability

The record of the Lean proof of [[WeakStar-Ball-Metrizable-Iff-Separable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.metrizableSpace_weakDual_closedBall_iff_separableSpace`, in `AnalysisBase.FunctionalAnalysis.Separability`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `LinearEquiv.injective`, `Submodule.smul_mem`, `Submodule.zero_mem`, `div_lt_iff₀`, `div_mul_cancel₀`, `exists_nat_gt`, `inv_mul_cancel₀`, `inv_ne_zero`, `map_zero`, `mul_comm`, `one_div_pos`, `smul_apply`, `smul_eq_mul`, `smul_eq_zero`, `sub_eq_zero_of_eq`, `zero_apply`
- Mathlib.Analysis (14): `Seminorm.finset_sup_apply_lt`, `Seminorm.mem_ball_zero`, `Submodule.convex`, `WeakDual.isCompact_closedBall`, `WeakDual.metrizable_of_isCompact`, `WeakDual.withSeminorms`, `WithSeminorms.mem_nhds_iff`, `dist_zero_right`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_inv`, `norm_norm`, `norm_smul`, `norm_zero`
- Mathlib.Data (7): `Finset.countable_toSet`, `Nat.cast_add_one_pos`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_iUnion`, `Set.ext`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Submodule.subset_span`
- Mathlib.Order (4): `Filter.mem_comap`, `LT.lt.trans`, `Set.mem_iUnion`, `lt_irrefl`
- Mathlib.Topology (11): `Metric.ball_mem_nhds`, `Metric.mem_ball`, `Set.Countable.isSeparable`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.span`, `TopologicalSpace.isSeparable_univ_iff`, `dist_pos`, `dist_self`, `nhds_subtype_eq_comap`

The proof also uses 284 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
