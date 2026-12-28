---
note: "Schaefer-Fixed-Point-Convex"
lean_digest: "sha256:71a45bf4d8a4dee24ca2185acbcfa7205a84b87ab09b1c35bac31d09fb955f4b"
---

<!-- generated:start -->
# Proof of Schaefer's fixed-point theorem on a closed convex set

The record of the Lean proof of [[Schaefer-Fixed-Point-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FixedPoints.schaefer_fixed_point_convex`, in `AnalysisBase.FixedPoints.Schaefer`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Schauder-Fixed-Point]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Right.add_pos_of_nonneg_of_pos`, `add_sub_cancel`, `add_zero`, `div_le_iff₀`, `div_le_one`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_self`, `mul_le_mul_of_nonneg_left`, `neg_eq_zero`, `neg_neg_of_pos`, `one_smul`, `smul_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`
- Mathlib.Analysis (12): `Bornology.IsBounded.exists_norm_le`, `Convex.closure`, `Convex.inter`, `Real.norm_of_nonneg`, `TotallyBounded.convexHull`, `continuous_norm`, `convexHull_min`, `convex_closedBall`, `convex_convexHull`, `mem_closedBall_zero_iff`, `norm_smul`, `subset_convexHull`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_subset_left`, `Set.inter_subset_right`
- Mathlib.Order (11): `LE.le.trans`, `LT.lt.le`, `LT.lt.trans`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`
- Mathlib.Topology (20): `Bornology.IsBounded.subset`, `Continuous.comp_continuousOn`, `Continuous.div`, `Continuous.max`, `Continuous.smul`, `ContinuousOn.mono`, `IsClosed.inter`, `IsCompact.image`, `IsCompact.totallyBounded`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall_self`, `TotallyBounded.closure`, `TotallyBounded.isCompact_of_isClosed`, `TotallyBounded.subset`, `closure_minimal`, `continuous_const`, `continuous_id`, `isClosed_closure`, `subset_closure`

The proof also uses 173 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
