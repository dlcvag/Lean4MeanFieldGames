---
note: "MemLp-Of-Mfg-Hamiltonian-Growth"
lean_digest: "sha256:83af145994edc0e69bc178e0d7cfa4f066e8658c21c2f6e16e0974db3a8499be"
---

<!-- generated:start -->
# Proof of Hamiltonian growth gives the dual density exponent

The record of the Lean proof of [[MemLp-Of-Mfg-Hamiltonian-Growth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.memLp_of_mfg_hamiltonian_growth`, in `AnalysisBase.Lp.GrowthExponents`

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

- Mathlib.Algebra (2): `mul_div_cancel_left₀`, `neg_neg_of_pos`
- Mathlib.Basic (2): `ENNReal.ofReal_div_of_pos`, `ENNReal.toReal_ofReal`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (5): `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.mono'`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.norm_rpow_div`
- Mathlib.Order (3): `LT.lt.le`, `LT.lt.ne'`, `lt_of_not_ge`

The proof also uses 117 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
