---
note: "Log-Density-Lp-Split-Bound"
lean_digest: "sha256:8f74793f15b5832afe15148823ea484e55cf80313b83153f2ebe1b5decec5d97"
---

<!-- generated:start -->
# Proof of Split Lp bound for the logarithm of a probability density

The record of the Lean proof of [[Log-Density-Lp-Split-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_integral_abs_log_rpow_le`, in `AnalysisBase.Lp.RegularityInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `abs_of_nonneg`, `abs_of_nonpos`, `add_comm`, `add_le_add`, `div_div_eq_mul_div`, `div_one`, `mul_le_mul'`, `mul_one`, `neg_neg_of_pos`, `one_div`, `one_div_mul_cancel`, `one_div_pos`, `one_mul`, `one_ne_zero`, `zero_lt_one`
- Mathlib.Analysis (11): `Real.log_inv`, `Real.log_le_rpow_div`, `Real.log_nonneg`, `Real.log_nonpos`, `Real.mul_rpow`, `Real.one_le_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`
- Mathlib.Basic (4): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (12): `AEMeasurable.nullMeasurableSet_preimage`, `MeasureTheory.Integrable.aemeasurable`, `MeasureTheory.NullMeasurableSet.compl`, `MeasureTheory.ae_restrict_mem₀`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.lintegral_add_compl₀`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setLIntegral_le_lintegral`, `measurableSet_Iic`
- Mathlib.Order (12): `Filter.Eventually.mono`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`

The proof also uses 220 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
