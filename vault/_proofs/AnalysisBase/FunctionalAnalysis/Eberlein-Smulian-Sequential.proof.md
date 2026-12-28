---
note: "Eberlein-Smulian-Sequential"
lean_digest: "sha256:07264784c77d569cddd1ccd5d10bcd3777e371a3d66d53baf9332a28e067a735"
---

<!-- generated:start -->
# Proof of Weak sequential compactness in reflexive spaces

The record of the Lean proof of [[Eberlein-Smulian-Sequential]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.exists_subseq_weakly_tendsto_of_reflexive`, in `AnalysisBase.FunctionalAnalysis.ReflexiveGeneral`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Reflexive-Closed-Subspace]]
- [[Weak-Sequential-Compactness]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Submodule.smul_mem`, `Submodule.zero_mem`, `abs_inv`, `div_mul_cancel₀`, `div_pos`, `inv_mul_cancel₀`, `le_inv_mul_iff₀'`, `map_zero`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_pos`, `one_div`, `smul_eq_mul`, `sub_apply`, `sub_zero`, `zero_apply`
- Mathlib.Analysis (14): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Real.norm_eq_abs`, `Submodule.convex`, `abs_norm`, `dist_eq_norm`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_le_insert'`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sub_rev`, `norm_zero`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_range`, `Set.ext`, `Set.mem_univ`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Submodule.subset_span`
- Mathlib.Order (7): `LT.lt.le`, `le_of_lt`, `le_refl`, `lt_irrefl`, `lt_of_le_of_ne`, `lt_of_le_of_ne'`, `not_le`
- Mathlib.Topology (12): `DenseRange.separableSpace`, `Function.Surjective.denseRange`, `Metric.isBounded_range_iff`, `Metric.mem_closure_range_iff`, `Set.Countable.isSeparable`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `TopologicalSpace.IsSeparable.closure`, `TopologicalSpace.IsSeparable.separableSpace`, `TopologicalSpace.IsSeparable.span`, `TopologicalSpace.exists_dense_seq`, `TopologicalSpace.isSeparable_univ_iff`

The proof also uses 273 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
