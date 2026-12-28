---
note: "Schauder-Projection"
lean_digest: "sha256:1204fd3b29036735dbd4c32c6bbebea029df07c7660ae9ff9ca01985458e586d"
---

<!-- generated:start -->
# Proof of Schauder projection on a compact subset of a normed space

The record of the Lean proof of [[Schauder-Projection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FixedPoints.schauder_projection`, in `AnalysisBase.FixedPoints.Schauder`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_lt_sum`, `Finset.sum_mul`, `Finset.sum_smul`, `Finset.sum_sub_distrib`, `div_nonneg`, `div_pos`, `div_self`, `mul_le_mul_of_nonneg_left`, `mul_lt_mul_of_pos_left`, `one_mul`, `one_smul`, `smul_sub`, `sub_eq_zero_of_eq`, `zero_div`
- Mathlib.Analysis (9): `Continuous.norm`, `Convex.sum_mem`, `Real.norm_of_nonneg`, `convex_convexHull`, `dist_eq_norm`, `norm_smul`, `norm_sub_rev`, `norm_sum_le`, `subset_convexHull`
- Mathlib.Data (4): `Nat.cast_zero`, `Set.Finite.coe_toFinset`, `Set.Finite.mem_toFinset`, `Set.mem_iUnion₂`
- Mathlib.Order (8): `LT.lt.le`, `eq_or_lt_of_le`, `le_antisymm`, `le_max_left`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (13): `Continuous.continuousOn`, `Continuous.max`, `Continuous.sub`, `ContinuousOn.div`, `ContinuousOn.smul`, `IsCompact.elim_finite_subcover_image`, `Metric.isOpen_ball`, `Metric.mem_ball_self`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_const`, `continuous_finsetSum`, `continuous_id`

The proof also uses 197 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
