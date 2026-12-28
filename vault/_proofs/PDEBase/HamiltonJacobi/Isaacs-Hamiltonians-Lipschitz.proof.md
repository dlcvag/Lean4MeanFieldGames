---
note: "Isaacs-Hamiltonians-Lipschitz"
lean_digest: "sha256:013a3794a9a8605303ecdce5f40e30c8a95d9ae1a7c178f3b7626b6afccd7213"
---

<!-- generated:start -->
# Proof of The Hamiltonians of a differential game are Lipschitz and ordered

The record of the Lean proof of [[Isaacs-Hamiltonians-Lipschitz]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.isaacsHamiltonians_lipschitz_and_le`, in `PDEBase.HamiltonJacobi.IsaacsHamiltonians`

## Prerequisites

### Used in the statement

- [[Isaacs-Hamiltonians]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `abs_add_le`, `abs_le`, `abs_lt`, `abs_sub`, `abs_sub_comm`, `add_le_add`, `add_lt_add`, `le_abs_self`, `le_neg`, `mul_le_mul_of_nonneg_right`, `neg_le`, `neg_le_neg`
- Mathlib.Analysis (5): `Continuous.inner`, `abs_real_inner_le_norm`, `inner_sub_left`, `inner_sub_right`, `norm_nonneg`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_iInter₂`, `Set.mem_iUnion₂`, `Set.mem_univ`
- Mathlib.Order (16): `Filter.biInter_finset_mem`, `Filter.eventually_iff_exists_mem`, `Filter.mem_prod_iff`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.mem_iUnion`, `ciInf_le`, `ciSup_le`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_of_not_gt`, `le_rfl`, `lt_of_not_ge`
- Mathlib.Topology (22): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.neg`, `Continuous.prodMk`, `ContinuousAt.eq_1`, `IsCompact.bddAbove`, `IsCompact.bddBelow`, `IsCompact.elim_finite_subcover`, `Metric.tendsto_nhds`, `Real.dist_eq`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_swap`, `interior_subset`, `isCompact_range`, `isCompact_univ`, `isOpen_interior`, `mem_interior_iff_mem_nhds`, `mem_of_mem_nhds`, `nhds_prod_eq`

The proof also uses 229 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
