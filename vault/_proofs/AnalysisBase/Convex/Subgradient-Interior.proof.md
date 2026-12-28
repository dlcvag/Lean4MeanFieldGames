---
note: "Subgradient-Interior"
lean_digest: "sha256:000e3b389a2ed0cbb9a37c1a88e201b1e4c14687ec95bb5993d349ba3328035d"
---

<!-- generated:start -->
# Proof of Subgradients in the interior of the domain

The record of the Lean proof of [[Subgradient-Interior]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.subdifferential_nonempty_interior`, in `AnalysisBase.Convex.Subgradients`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Interior-Lipschitz]]
- [[Subgradient-At-Continuity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `map_sub`, `mul_one`, `smul_eq_mul`, `sub_zero`, `zero_add`
- Mathlib.Analysis (3): `Convex.combo_interior_self_mem_interior`, `Convex.interior`, `ConvexOn.subset`
- Mathlib.Data (9): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `EReal.coe_toReal`, `Int.cast_neg`, `Int.cast_one`, `Nat.cast_one`, `Nat.cast_zero`, `eq_intCast`, `eq_natCast`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (3): `LT.lt.ne`, `le_of_not_gt`, `lt_top_iff_ne_top`
- Mathlib.Topology (5): `ContinuousOn.continuousAt`, `LipschitzOnWith.continuousOn`, `Metric.ball_mem_nhds`, `interior_subset`, `isOpen_interior`

The proof also uses 235 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
