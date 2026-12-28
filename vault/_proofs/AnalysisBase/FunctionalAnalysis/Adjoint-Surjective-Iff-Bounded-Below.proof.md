---
note: "Adjoint-Surjective-Iff-Bounded-Below"
lean_digest: "sha256:04916f36d8e5cd59d6735cc3794b7faf1c7628cc508a24f229bbf5ea8e1fa4e4"
---

<!-- generated:start -->
# Proof of Surjectivity of the Adjoint via Lower Bounds on the Operator

The record of the Lean proof of [[Adjoint-Surjective-Iff-Bounded-Below]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.adjoint_surjective_iff_bounded_below`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Closed-Range-Theorem]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `LinearMap.ker_eq_bot`, `LinearMap.range_eq_top`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.mem_bot`, `Submodule.smul_mem`, `Submodule.zero_mem`, `div_mul_cancel₀`, `map_sub`, `map_zero`, `neg_eq_zero`, `smul_eq_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`
- Mathlib.Analysis (12): `ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range`, `ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective`, `Submodule.convex`, `dist_eq_norm`, `dist_zero_right`, `exists_dual_vector`, `geometric_hahn_banach_closed_point`, `norm_le_zero_iff`, `norm_ne_zero_iff`, `norm_nonneg`, `norm_pos_iff`, `norm_zero`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (2): `Submodule.le_orthogonalBilin_flip_orthogonalBilin`, `Submodule.orthogonalBilin_bot`
- Mathlib.Order (5): `LT.lt.le`, `eq_bot_iff`, `le_antisymm`, `le_of_not_gt`, `lt_irrefl`
- Mathlib.Topology (11): `AntilipschitzWith.le_mul_dist`, `AntilipschitzWith.of_le_mul_dist`, `ContinuousLinearMap.isClosed_ker`, `IsClosed.preimage`, `IsClosed.submodule_topologicalClosure_eq`, `Submodule.isClosed_topologicalClosure`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_minimal`, `isClosed_biInter`, `isClosed_singleton`, `isClosed_univ`

The proof also uses 218 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
