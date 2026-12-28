---
note: "Wave-Duhamel-Integrable-1D"
lean_digest: "sha256:a488412b30f34ae0da40cfc7aea96b488dddc0038d673f435d1f2b6ad40b3c91"
---

<!-- generated:start -->
# Proof of Interval integrability for the 1D wave Duhamel formula

The record of the Lean proof of [[Wave-Duhamel-Integrable-1D]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Hyperbolic.waveDuhamel_intervalIntegrable`, in `PDEBase.Hyperbolic.WaveDuhamel`

## Prerequisites

### Used in the statement

None.

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (20): `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_lt`, `abs_nonneg`, `abs_sub_abs_le_abs_sub`, `add_halves`, `add_le_add`, `add_lt_add`, `div_one`, `div_pos`, `le_abs_self`, `mul_lt_mul_of_pos_left`, `mul_one`, `mul_pos`, `neg_le_abs`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_zero`
- Mathlib.Analysis (3): `IsCompact.exists_bound_of_continuousOn`, `dist_eq_norm`, `norm_add_le`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (7): `Continuous.intervalIntegrable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.congr`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_of_norm_le_const`
- Mathlib.Order (17): `LT.lt.le`, `Set.uIcc_of_le`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_total`, `le_trans`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `min_le_left`, `min_le_right`, `ne_of_gt`, `sup_of_le_right`
- Mathlib.Topology (15): `ContinuousOn.add`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.prodMk`, `ContinuousOn.sub`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `Metric.continuousWithinAt_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `continuousOn_const`, `continuousOn_id`, `continuousOn_univ`, `dist_self`

The proof also uses 228 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
