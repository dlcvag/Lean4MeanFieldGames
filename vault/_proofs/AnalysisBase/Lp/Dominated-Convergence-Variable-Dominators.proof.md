---
note: "Dominated-Convergence-Variable-Dominators"
lean_digest: "sha256:839b96f263183e136c02790345e52a2c8396141d88cb57e2eaf978e6716a6c6d"
---

<!-- generated:start -->
# Proof of Dominated Convergence with Variable Dominators

The record of the Lean proof of [[Dominated-Convergence-Variable-Dominators]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.dominated_convergence_variable_dominators`, in `AnalysisBase.Lp.Lusin`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (14): `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_sub`, `abs_zero`, `add_zero`, `le_abs_self`, `neg_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_zero`, `two_mul`
- Mathlib.Analysis (1): `Real.norm_eq_abs`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (20): `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.AEStronglyMeasurable.sup`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.ae_all_iff`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `aestronglyMeasurable_of_tendsto_ae`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `le_max_left`, `le_max_right`, `le_of_not_gt`, `le_refl`, `le_total`, `max_le`, `max_self`
- Mathlib.Topology (7): `Filter.Tendsto.abs`, `Filter.Tendsto.add`, `Filter.Tendsto.max`, `Filter.Tendsto.sub`, `le_of_tendsto_of_tendsto`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 202 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
