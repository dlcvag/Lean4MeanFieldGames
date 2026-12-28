---
note: "Integrable-Mfg-Segment-Majorant"
lean_digest: "sha256:9de5c6e397b6e1a1aab6d51af154417edf178f244b266408bd27b8fed87bdaf7"
---

<!-- generated:start -->
# Proof of An integrable MFG segment majorant

The record of the Lean proof of [[Integrable-Mfg-Segment-Majorant]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.integrable_mfg_segment_majorant`, in `AnalysisBase.Lp.GrowthExponents`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_nonneg`, `abs_of_nonneg`, `add_nonneg`, `div_one`, `div_pos`, `lt_div_iff₀`, `mul_div_cancel_left₀`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_lt_mul_of_lt_of_le`, `one_mul`, `one_ne_zero`, `sub_pos_of_lt`
- Mathlib.Analysis (2): `Real.norm_of_nonneg`, `norm_nonneg`
- Mathlib.Basic (6): `ENNReal.ofReal_div_of_pos`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.conjExponent`, `Real.HolderConjugate.ennrealOfReal`, `Real.HolderConjugate.symm`, `Real.HolderTriple.ennrealOfReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (6): `MeasureTheory.Integrable.add`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.fun_mul`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.norm_rpow_div`
- Mathlib.Order (5): `LT.lt.le`, `LT.lt.ne'`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 215 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
