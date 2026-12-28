---
note: "Cone-Constraint-Sets-Closed-Convex"
lean_digest: "sha256:78682e8fb959c79ed56b6918fa5b46539e661723bfe45395ef639b9e2b121416"
---

<!-- generated:start -->
# Proof of Closedness and convexity of cone-constraint feasible sets

The record of the Lean proof of [[Cone-Constraint-Sets-Closed-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.isClosed_convex_coneConstraint_sets`, in `AnalysisBase.Convex.ConeConstraints`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Submodule.add_mem`, `Submodule.zero_mem`, `add_smul`, `map_sub`, `mul_one`, `one_smul`, `sub_zero`, `zero_add`
- Mathlib.Analysis (1): `ProperCone.hyperplane_separation_point`
- Mathlib.Data (7): `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `eq_intCast`, `eq_natCast`
- Mathlib.Geometry (1): `PointedCone.smul_mem`
- Mathlib.Order (2): `Set.mem_iInter`, `le_of_not_gt`
- Mathlib.Topology (9): `Continuous.comp`, `Continuous.prodMk`, `IsClosed.preimage`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_snd`, `isClosed_biInter`, `lowerSemicontinuousOn_iff_isClosed_epigraph`

The proof also uses 201 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
