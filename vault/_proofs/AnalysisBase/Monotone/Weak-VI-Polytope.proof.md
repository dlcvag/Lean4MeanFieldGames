---
note: "Weak-VI-Polytope"
lean_digest: "sha256:4717be982504d94c4c50ad3885b8dc1e8e213afa5c8c376dd98bfadca2687e07"
---

<!-- generated:start -->
# Proof of Weak variational inequality on a polytope

The record of the Lean proof of [[Weak-VI-Polytope]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Monotone.exists_weak_vi_convexHull`, in `AnalysisBase.Monotone.VariationalInequality`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Monotone-Operator]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (30): `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_le_sum`, `Finset.sum_pi_single'`, `Finset.sum_smul`, `Finset.sum_sub_distrib`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_mul`, `add_nonneg`, `map_add`, `map_sub`, `map_sum`, `map_zero`, `mul_assoc`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_sub`, `neg_eq_zero`, `one_mul`, `one_smul`, `smul_sub`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_self`, `zero_le_one`
- Mathlib.Analysis (6): `ConcaveOn.quasiconcaveOn`, `Convex.sum_mem`, `ConvexOn.quasiconvexOn`, `Set.Finite.isCompact_convexHull`, `convex_convexHull`, `subset_convexHull`
- Mathlib.Data (6): `Finset.finite_toSet`, `Finset.insert_nonempty`, `Finset.mem_insert_of_mem`, `Finset.mem_univ`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (5): `Set.mem_iInter`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_update_iff`
- Mathlib.Topology (18): `Continuous.comp`, `Continuous.continuousOn`, `Continuous.mul`, `Continuous.sub`, `ContinuousOn.lowerSemicontinuousOn`, `ContinuousOn.upperSemicontinuousOn`, `IsClosed.inter`, `IsCompact.inter_iInter_nonempty`, `IsCompact.of_isClosed_subset`, `Sion.exists_isSaddlePointOn`, `continuous_apply`, `continuous_const`, `continuous_finsetSum`, `continuous_id`, `isClosed_eq`, `isClosed_iInter`, `isClosed_le`, `isCompact_univ_pi`

The proof also uses 231 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
