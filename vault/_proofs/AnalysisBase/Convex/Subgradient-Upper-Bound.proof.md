---
note: "Subgradient-Upper-Bound"
lean_digest: "sha256:1687f5e64d3c7c2e0a3ab384ccaf210c007fca5e112aeec8963f5698ed397978"
---

<!-- generated:start -->
# Proof of Subgradients from a local upper bound

The record of the Lean proof of [[Subgradient-Upper-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.subdifferential_nonempty_of_upper_bound`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Local-Lipschitz-Upper-Bound]]
- [[Subgradient-At-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (6): `div_pos`, `map_sub`, `mul_one`, `smul_eq_mul`, `sub_zero`, `zero_add`
- Mathlib.Analysis (3): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `ConvexOn.subset`
- Mathlib.Data (9): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_toReal`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `Filter.mem_of_superset`, `LT.lt.ne`, `le_of_not_gt`, `lt_top_iff_ne_top`
- Mathlib.Topology (6): `ContinuousOn.continuousAt`, `LipschitzOnWith.continuousOn`, `Metric.ball_mem_nhds`, `interior_subset`, `isOpen_interior`, `mem_interior_iff_mem_nhds`

The proof also uses 239 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
