---
note: "Four-Sq-Sqrt-Sub-Le-Log"
lean_digest: "sha256:89e4da7f542059cdaadc457f2b63939495443d98d48112800a6cd82d3159081d"
---

<!-- generated:start -->
# Proof of Square-root bound by the logarithmic monotonicity

The record of the Lean proof of [[Four-Sq-Sqrt-Sub-Le-Log]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Convex.four_mul_sq_sqrt_sub_le`, in `AnalysisBase.Convex.LogInequalities`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (25): `Even.pow_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `add_pos'`, `div_le_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `even_two_mul`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `one_le_div`, `one_mul`, `one_ne_zero`, `pow_pos`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonneg_of_le`, `sub_pos`, `sub_self`, `zero_div`, `zero_lt_one`
- Mathlib.Analysis (17): `ContinuousOn.log`, `HasDerivAt.add_const`, `HasDerivAt.congr_simp`, `HasDerivAt.const_mul`, `HasDerivAt.div`, `HasDerivAt.sub`, `HasDerivAt.sub_const`, `Real.hasDerivAt_log`, `Real.log_div`, `Real.log_one`, `Real.log_pow`, `Real.sq_sqrt`, `Real.sqrt_le_sqrt`, `Real.sqrt_mul`, `Real.sqrt_one`, `exists_hasDerivAt_eq_slope`, `hasDerivAt_id`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Order (11): `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `eq_or_lt_of_le`, `le_of_lt`, `le_of_not_gt`, `le_total`, `lt_of_lt_of_le`, `ne_of_gt`
- Mathlib.Topology (6): `ContinuousOn.add`, `ContinuousOn.div`, `ContinuousOn.mul`, `ContinuousOn.sub`, `continuousOn_const`, `continuousOn_id`

The proof also uses 311 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
