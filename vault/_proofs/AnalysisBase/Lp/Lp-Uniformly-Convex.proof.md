---
note: "Lp-Uniformly-Convex"
lean_digest: "sha256:38c1a73680399aee51119dd3758ea8bd7902028c7f8580532c5c389613a3a477"
---

<!-- generated:start -->
# Proof of Uniform convexity of Lp

The record of the Lean proof of [[Lp-Uniformly-Convex]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.uniformConvexSpace_lp`, in `AnalysisBase.Lp.ClarksonSecond`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Uniform-Convex-Space]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[Clarkson-Second-Inequality]]
- [[Lp-Uniformly-Convex-Two]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (11): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `abs_of_pos`, `add_pos'`, `div_pos`, `mul_one_div_cancel`, `mul_pos`, `neg_neg_of_pos`, `one_div_nonneg`, `one_div_pos`, `sub_pos`, `zero_lt_one`
- Mathlib.Analysis (10): `Real.norm_eq_abs`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `norm_nonneg`, `norm_smul`
- Mathlib.Basic (3): `ENNReal.ofNat_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_lt_toReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (14): `Eq.le`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`

The proof also uses 230 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
