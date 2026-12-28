---
note: "Kuhn-Tucker-Convex-Constraints"
lean_digest: "sha256:e3446cb775dc0f154c5f379e72a99ce91795cfcea161914f5b8549b7d82bffb1"
---

<!-- generated:start -->
# Proof of Kuhn–Tucker theorem for convex inequality constraints

The record of the Lean proof of [[Kuhn-Tucker-Convex-Constraints]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.kuhn_tucker`, in `AnalysisBase.Convex.ConeConstraints`

## Prerequisites

### Used in the statement

- [[Mathlib-Convex-On]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]
- [[Proper-Function]]
- [[Subdifferential]]

## Theorems used in the proof

- [[Cone-Slater-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (28): `Finset.sum_congr`, `Finset.sum_eq_zero`, `Finset.sum_eq_zero_iff_of_nonpos`, `Finset.sum_nonpos`, `Finset.univ_sum_single`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Submodule.zero_mem`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `map_add`, `map_sum`, `mul_comm`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `neg_apply`, `neg_eq_zero`, `neg_neg_iff_pos`, `neg_neg_of_pos`, `neg_nonneg`, `neg_pos`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_le_one`, `zero_sub`
- Mathlib.Data (6): `EReal.bot_lt_coe`, `EReal.coe_le_coe_iff`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`
- Mathlib.Geometry (2): `PointedCone.coe_positive`, `PointedCone.smul_mem`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (9): `Filter.iInter_mem`, `LE.le.trans`, `Pi.le_def`, `iInf₂_le`, `le_antisymm`, `le_iInf₂`, `le_max_left`, `le_max_right`, `le_of_not_gt`
- Mathlib.Topology (5): `Continuous.continuousAt`, `ContinuousAt.preimage_mem_nhds`, `Ici_mem_nhds`, `continuous_apply`, `mem_interior_iff_mem_nhds`

The proof also uses 241 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
