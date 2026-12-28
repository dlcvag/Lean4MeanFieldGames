---
note: "Subdifferential-Differentiable"
lean_digest: "sha256:743b5f5862ef907d0a69593ae47d6b5bd96544e559d3d04938a7cdc766396828"
---

<!-- generated:start -->
# Proof of The subdifferential at a point of differentiability

The record of the Lean proof of [[Subdifferential-Differentiable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.subdifferential_eq_singleton_of_hasFDerivAt`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Subgradient-Upper-Bound]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (3): `map_sub`, `neg_neg_of_pos`, `sub_eq_zero`
- Mathlib.Analysis (4): `ContinuousLinearMap.hasFDerivAt`, `HasFDerivAt.continuousAt`, `HasFDerivAt.sub`, `IsLocalMin.hasFDerivAt_eq_zero`
- Mathlib.Data (6): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_toReal`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_singleton_iff_nonempty_unique_mem`
- Mathlib.Order (6): `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.ne`, `le_of_not_gt`, `lt_of_not_ge`
- Mathlib.Topology (4): `Metric.mem_nhds_iff`, `eventually_le_nhds`, `interior_subset`, `mem_interior_iff_mem_nhds`

The proof also uses 155 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
