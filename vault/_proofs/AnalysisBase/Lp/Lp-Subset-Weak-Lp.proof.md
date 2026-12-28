---
note: "Lp-Subset-Weak-Lp"
lean_digest: "sha256:318a000b86f7c48f6cac773e2c56e4a1aa03bff59be190f4e5c5961135fb9dbe"
---

<!-- generated:start -->
# Proof of Chebyshev Inequality and Embedding of $L^p$ into Weak $L^p$

The record of the Lean proof of [[Lp-Subset-Weak-Lp]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.lp_subset_weak_lp`, in `AnalysisBase.Lp.Marcinkiewicz`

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

- Mathlib.Algebra (7): `div_nonneg`, `div_self`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_one_div`, `one_div`, `zero_le_one`
- Mathlib.Analysis (4): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`
- Mathlib.Basic (1): `ENNReal.toReal_pos`
- Mathlib.MeasureTheory (3): `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.mul_meas_ge_le_pow_eLpNorm'`
- Mathlib.Order (6): `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `iSup_le`, `le_of_lt`, `le_refl`

The proof also uses 69 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
