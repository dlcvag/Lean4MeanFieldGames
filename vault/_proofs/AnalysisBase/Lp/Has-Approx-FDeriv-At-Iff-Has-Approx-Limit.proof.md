---
note: "Has-Approx-FDeriv-At-Iff-Has-Approx-Limit"
lean_digest: "sha256:1f3e7e99505a1e8365f7f204370286a257ec77b382bad11c4ee212191e511fc7"
---

<!-- generated:start -->
# Proof of Approximate Fréchet derivative as an approximate limit of the difference quotient

The record of the Lean proof of [[Has-Approx-FDeriv-At-Iff-Has-Approx-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.hasApproxFDerivAt_iff_hasApproxLimit`, in `AnalysisBase.Lp.ApproximateDifferentiability`

## Prerequisites

### Used in the statement

- [[Has-Approx-FDeriv-At]]
- [[Has-Approx-Limit]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_of_nonneg`, `half_lt_self`, `half_pos`, `inv_mul_cancel_left₀`, `inv_nonneg`, `map_zero`, `mul_comm`, `mul_inv_cancel_left₀`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_right`, `sub_self`, `sub_zero`, `zero_le`
- Mathlib.Analysis (5): `Real.norm_eq_abs`, `norm_nonneg`, `norm_smul`, `norm_sub_pos_iff`, `norm_zero`
- Mathlib.Basic (1): `ENNReal.div_le_div_right`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (1): `MeasureTheory.measure_mono`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `lt_of_not_ge`
- Mathlib.Topology (2): `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 188 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
