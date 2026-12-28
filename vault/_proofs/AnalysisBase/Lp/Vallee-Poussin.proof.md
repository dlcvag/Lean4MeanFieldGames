---
note: "Vallee-Poussin"
lean_digest: "sha256:825f6de4a171d702422820954496cd164aa1afe4c535efba8ba3b481ba2563de"
---

<!-- generated:start -->
# Proof of The de la Vallée-Poussin criterion

The record of the Lean proof of [[Vallee-Poussin]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.uniformIntegrable_of_lintegral_superlinear_le`, in `AnalysisBase.Lp.ValleePoussin`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Unif-Integrable]]
- [[Mathlib-Uniform-Integrable]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `div_le_iff₀`, `inv_mul_le_iff₀`, `inv_pos_of_pos`, `le_add_of_nonneg_right`, `le_div_iff₀`, `le_inv_mul_iff₀`, `mul_le_mul'`, `zero_le`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (2): `Real.enorm_eq_ofReal_abs`, `enorm_zero`
- Mathlib.Basic (9): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_pos`, `NNReal.coe_le_coe`, `Real.le_coe_toNNReal`, `eq_or_ne`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (10): `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.indicator₀`, `MeasureTheory.AEStronglyMeasurable.nnnorm`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.uniformIntegrable_of`, `aemeasurable_const`, `nullMeasurableSet_le`
- Mathlib.Order (12): `Filter.eventually_atTop`, `Filter.tendsto_atTop`, `LE.le.trans`, `LT.lt.ne'`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_refl`, `le_rfl`, `le_top`, `lt_of_lt_of_le`

The proof also uses 123 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
