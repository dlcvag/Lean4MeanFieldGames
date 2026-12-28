---
note: "Weighted-Ratio-Density-Lp-Bound"
lean_digest: "sha256:48bf3bddcd900a5d5e10b540fb04495f8ce4472e3fb8792a6e78d919f6447a7e"
---

<!-- generated:start -->
# Proof of Weighted ratio-density Lp bound

The record of the Lean proof of [[Weighted-Ratio-Density-Lp-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integral_mul_rpow_le_rpow_mul_rpow`, in `AnalysisBase.Lp.RegularityInequalities`
- `AnalysisBase.Lp.integral_mul_rpow_le_add_integral`, in `AnalysisBase.Lp.RegularityInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (24): `add_le_add`, `add_sub_cancel_left`, `add_sub_cancel_right`, `div_le_one`, `div_lt_one`, `div_one`, `div_pos`, `div_self`, `mul_assoc`, `mul_div_cancel₀`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `neg_neg_of_pos`, `one_div`, `one_div_one_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_nonneg`, `sub_self`, `zero_lt_one`
- Mathlib.Analysis (9): `Real.geom_mean_le_arith_mean2_weighted`, `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.rpow_add`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_zero`
- Mathlib.Basic (5): `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.ennrealOfReal`, `Real.holderConjugate_iff`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (13): `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (15): `Filter.Eventually.mono`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_ge`, `le_of_not_gt`, `le_refl`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 259 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
