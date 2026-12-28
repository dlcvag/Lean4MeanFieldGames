---
note: "Schauder-Compact-Adjoint"
lean_digest: "sha256:bab0a85583c12c3c04546bde213f8d6573f04cdd4ac1a68816b5671e7936d920"
---

<!-- generated:start -->
# Proof of Schauder's Theorem on Compact Adjoints

The record of the Lean proof of [[Schauder-Compact-Adjoint]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.schauder_compact_adjoint`, in `AnalysisBase.FunctionalAnalysis.CompactOperators`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `add_le_add`, `div_pos`, `inv_mul_cancel₀`, `map_sub`, `map_zero`, `mul_comm`, `mul_inv_cancel₀`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_pos`, `one_mul`, `one_smul`, `smul_smul`, `sub_apply`, `sub_self`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (18): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `IsCompactOperator.comp_clm`, `IsCompactOperator.isCompact_closure_image_closedBall`, `LinearIsometry.isometry`, `Real.norm_of_nonneg`, `dist_eq_norm`, `isCompactOperator_iff_isCompact_closure_image_closedBall`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_eq_zero`, `norm_inv`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_sub_le`, `norm_zero`, `pi_norm_le_iff_of_nonneg`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Set.Finite.to_subtype`, `eq_or_ne`
- Mathlib.Data (7): `Finset.le_sup`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.finite_range`, `Set.image_comp`, `Set.mem_iUnion₂`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (8): `LE.le.trans_lt`, `LT.lt.le`, `Set.mem_iUnion`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`, `lt_of_not_ge`
- Mathlib.Topology (13): `ContinuousLinearMap.ext`, `IsCompact.totallyBounded`, `Isometry.isUniformInducing`, `Metric.finite_approx_of_totallyBounded`, `Metric.mem_ball`, `Metric.totallyBounded_iff`, `TotallyBounded.closure`, `TotallyBounded.isCompact_of_isClosed`, `TotallyBounded.subset`, `dist_le_pi_dist`, `isClosed_closure`, `subset_closure`, `totallyBounded_image_iff`

The proof also uses 301 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
