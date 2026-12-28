---
note: "Lp-Uniformly-Convex-Two"
lean_digest: "sha256:475c3b42fd0e1c95727618b1345035515a1377ad210eb7038fd34a4c4103a48e"
---

<!-- generated:start -->
# Proof of $L^p$ is uniformly convex for $p \ge 2$

The record of the Lean proof of [[Lp-Uniformly-Convex-Two]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.uniformConvexSpace_of_two_le`, in `AnalysisBase.Lp.Clarkson`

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

- [[Clarkson-First-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `add_zero`, `div_pos`, `div_self`, `mul_le_mul_of_nonneg_left`, `mul_one`, `mul_one_div`, `pow_one`, `sub_eq_zero_of_eq`
- Mathlib.Analysis (9): `Real.one_rpow`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_lt_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `norm_nonneg`
- Mathlib.Basic (2): `ENNReal.toReal_mono`, `ENNReal.toReal_ofNat`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (11): `Eq.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`

The proof also uses 164 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
