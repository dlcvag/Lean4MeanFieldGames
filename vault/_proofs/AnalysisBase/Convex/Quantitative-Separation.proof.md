---
note: "Quantitative-Separation"
lean_digest: "sha256:59ee2b8bafcc5a84afe74dac3700afcc7f796a48286955783bfa26cdd4aa69f7"
---

<!-- generated:start -->
# Proof of Quantitative strict separation

The record of the Lean proof of [[Quantitative-Separation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.quantitative_strict_separation`, in `AnalysisBase.Convex.Interfaces`

## Prerequisites

### Used in the statement

- [[Mathlib-Strong-Dual]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `add_le_add`, `add_sub_cancel_left`, `div_lt_iff₀`, `map_add`, `map_sub`, `mul_pos_of_neg_of_neg`, `neg_apply`, `neg_le_neg`, `neg_ne_zero`, `sub_sub_cancel_left`, `zero_apply`
- Mathlib.Analysis (7): `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm`, `Real.norm_eq_abs`, `convex_ball`, `dist_eq_norm`, `geometric_hahn_banach_open`, `norm_neg`, `norm_smul`
- Mathlib.Data (4): `EReal.coe_add`, `EReal.coe_le_coe_iff`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Order (5): `iSup_le`, `le_of_not_gt`, `le_rfl`, `le_total`, `lt_of_not_ge`
- Mathlib.Topology (3): `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_ball_self`

The proof also uses 192 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
