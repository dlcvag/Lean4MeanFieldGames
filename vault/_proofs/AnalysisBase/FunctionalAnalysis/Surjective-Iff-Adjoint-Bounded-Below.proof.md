---
note: "Surjective-Iff-Adjoint-Bounded-Below"
lean_digest: "sha256:4c835419bf8560149fad51216c0e2abe4ef12256136de7eea1fa401725b47c82"
---

<!-- generated:start -->
# Proof of Surjectivity of a Bounded Operator via Lower Bounds on Its Adjoint

The record of the Lean proof of [[Surjective-Iff-Adjoint-Bounded-Below]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.surjective_iff_adjoint_bounded_below`, in `AnalysisBase.FunctionalAnalysis.ClosedRange`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Closed-Range-Theorem]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `LinearMap.ker_eq_bot`, `LinearMap.mem_ker`, `LinearMap.mem_range`, `LinearMap.range_eq_top`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.ext`, `Submodule.mem_bot`, `map_sub`, `map_zero`, `sub_eq_zero`, `sub_self`, `zero_apply`
- Mathlib.Analysis (7): `ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range`, `ContinuousLinearMap.isClosed_range_iff_antilipschitz_of_injective`, `dist_eq_norm`, `dist_zero_right`, `norm_le_zero_iff`, `norm_nonneg`, `norm_zero`
- Mathlib.Basic (1): `NNReal.coe_nonneg`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.LinearAlgebra (2): `Submodule.mem_orthogonalBilin`, `Submodule.orthogonalBilin_bot`
- Mathlib.Order (3): `LT.lt.le`, `eq_bot_iff`, `le_of_not_gt`
- Mathlib.Topology (6): `AntilipschitzWith.le_mul_dist`, `AntilipschitzWith.of_le_mul_dist`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.ext_iff`, `ContinuousLinearMap.precomp_apply`, `isClosed_univ`

The proof also uses 204 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
