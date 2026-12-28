---
note: "Density-Power-Lq-Holder-Interpolation"
lean_digest: "sha256:ba82d60a52d664c53d907232c7d5bd3b47890be62e3d1dc5afda48f3fa0fceea"
---

<!-- generated:start -->
# Proof of Hölder interpolation for Lq norms of density powers

The record of the Lean proof of [[Density-Power-Lq-Holder-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_of_kappa`, in `AnalysisBase.Lp.RegularityInequalities`
- `AnalysisBase.Lp.integral_rpow_mul_le_of_sobolev_bound`, in `AnalysisBase.Lp.RegularityInequalities`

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

- Mathlib.Algebra (19): `add_pos'`, `div_one`, `div_pos`, `lt_div_iff₀`, `mul_le_mul_of_nonneg_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_one_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`, `zero_le_one`
- Mathlib.Analysis (10): `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.one_rpow`, `Real.rpow_add'`, `Real.rpow_add_le_add_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`
- Mathlib.Basic (5): `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.ennrealOfReal`, `Real.holderConjugate_iff`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (8): `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (12): `Filter.Eventually.mono`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 275 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
