---
note: "Kakutani-Reflexive-Iff-Weakly-Compact-Ball"
lean_digest: "sha256:a89811fbe8f5cf0c1a990a6addcb1d9bdf6cd3dd2cf19a84ef825ed6e752340c"
---

<!-- generated:start -->
# Proof of Kakutani's Theorem: Reflexivity and Weak Compactness of the Unit Ball

The record of the Lean proof of [[Kakutani-Reflexive-Iff-Weakly-Compact-Ball]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.kakutani_reflexive_iff_weakly_compact_ball`, in `AnalysisBase.FunctionalAnalysis.Kakutani`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]
- [[Mathlib-Normed-Space-Inclusion-In-Double-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Closed-Convex-Bounded-Weakly-Compact]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `abs_inv`, `abs_le`, `abs_mul`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `le_abs_self`, `map_neg`, `map_zero`, `mul_comm`, `mul_inv_cancel_left₀`, `mul_le_mul`, `one_mul`, `smul_apply`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `zero_le_one`
- Mathlib.Analysis (17): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Convex.linear_image`, `LinearMap.dualEmbedding_surjective`, `Real.norm_eq_abs`, `abs_norm`, `convex_closedBall`, `dist_zero_right`, `geometric_hahn_banach_closed_point`, `norm_eq_zero`, `norm_inv`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_smul`, `norm_zero`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (4): `LT.lt.le`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`
- Mathlib.Topology (6): `ContinuousLinearMap.ext`, `IsCompact.image`, `IsCompact.isClosed`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.mem_closedBall_self`

The proof also uses 245 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
