---
note: "Approx-FDeriv-Zero-Set-NullMeasurable"
lean_digest: "sha256:29d5fd5ab3215d6437c2e842fdacbfd3ddacfc22a0b3bab2b17067e7d1411dc6"
---

<!-- generated:start -->
# Proof of Approximate derivative vanishes almost everywhere on a measurable zero set

The record of the Lean proof of [[Approx-FDeriv-Zero-Set-NullMeasurable]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.ae_hasApproxFDerivAt_zero_of_nullMeasurableSet`, in `AnalysisBase.Lp.ApproximateDifferentiability`

## Prerequisites

### Used in the statement

- [[Has-Approx-FDeriv-At]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (5): `Set.indicator_of_notMem`, `mul_nonneg`, `sub_self`, `zero_apply`, `zero_le`
- Mathlib.Analysis (2): `norm_nonneg`, `norm_zero`
- Mathlib.Basic (1): `ENNReal.div_le_div_right`
- Mathlib.MeasureTheory (5): `Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet`, `MeasurableSet.compl`, `MeasureTheory.NullMeasurableSet.exists_measurable_subset_ae_eq`, `MeasureTheory.ae_restrict_iff'₀`, `MeasureTheory.measure_mono`
- Mathlib.Order (5): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `not_lt_of_ge`
- Mathlib.Topology (2): `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le'`

The proof also uses 117 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
