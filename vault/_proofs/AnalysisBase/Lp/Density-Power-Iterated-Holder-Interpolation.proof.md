---
note: "Density-Power-Iterated-Holder-Interpolation"
lean_digest: "sha256:6a51674dce0a1ed70ebbc8b63d359a547e3a66d600ac3a69153604e0e5a2da97"
---

<!-- generated:start -->
# Proof of Iterated Hölder interpolation for density powers

The record of the Lean proof of [[Density-Power-Iterated-Holder-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integral_rpow_mul_le_rpow_mul_rpow_iterated`, in `AnalysisBase.Lp.RegularityInequalities`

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

- Mathlib.Algebra (19): `add_pos'`, `add_sub_cancel_left`, `div_one`, `div_pos`, `div_self`, `lt_div_iff₀`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div_cancel`, `mul_pos`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_one_div`, `one_lt_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_pos_of_lt`
- Mathlib.Analysis (7): `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.rpow_add'`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`
- Mathlib.Basic (5): `ENNReal.ofReal_div_of_pos`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.ennrealOfReal`, `Real.holderConjugate_iff`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (8): `MeasureTheory.Integrable.congr`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.memLp_one_iff_integrable`
- Mathlib.Order (12): `Filter.Eventually.mono`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `le_of_lt`, `le_rfl`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 277 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
