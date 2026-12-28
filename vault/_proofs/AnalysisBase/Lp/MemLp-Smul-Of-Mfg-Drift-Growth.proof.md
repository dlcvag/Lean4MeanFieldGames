---
note: "MemLp-Smul-Of-Mfg-Drift-Growth"
lean_digest: "sha256:4fba5584733a0fb53d3637ab746de77e88932fa5dd855beb4e6a49624e413954"
---

<!-- generated:start -->
# Proof of Drift growth gives the dual gradient exponent

The record of the Lean proof of [[MemLp-Smul-Of-Mfg-Drift-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_smul_of_mfg_drift_growth`, in `AnalysisBase.Lp.GrowthExponents`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `div_one`, `div_pos`, `mul_one`, `mul_pos`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_pos_of_lt`
- Mathlib.Basic (3): `ENNReal.ofReal_div_of_pos`, `ENNReal.toReal_ofReal`, `Real.HolderTriple.ennrealOfReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.norm_rpow_div`, `MeasureTheory.MemLp.smul`
- Mathlib.Order (4): `LT.lt.le`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`

The proof also uses 201 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
