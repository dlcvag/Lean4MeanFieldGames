---
note: "Relative-Isoperimetric-Inequality"
lean_digest: "sha256:45fff6614e24d8e0c0a4f763212aa12a8f69326841e4c7e8b54881886d52631c"
---

<!-- generated:start -->
# Proof of Relative isoperimetric inequality on Euclidean balls

The record of the Lean proof of [[Relative-Isoperimetric-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.relative_isoperimetric_inequality`, in `AnalysisBase.BoundedVariation.IsoperimetricInequalities`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-E-Lp-Norm]]

## Theorems used in the proof

- [[BV-Poincare-Ball]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (17): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_neg`, `abs_of_nonneg`, `div_le_one`, `div_one`, `mul_assoc`, `mul_le_mul'`, `mul_one`, `neg_neg_of_pos`, `one_div`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `tsub_pos_of_lt`, `zero_sub`
- Mathlib.Analysis (5): `ENNReal.rpow_le_rpow`, `Real.enorm_eq_ofReal`, `Real.norm_ofNat`, `norm_inv`, `norm_zero`
- Mathlib.Basic (10): `ENNReal.div_ne_top`, `ENNReal.div_pos`, `ENNReal.mul_inv_cancel`, `ENNReal.mul_top`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.toReal_div`, `ENNReal.toReal_natCast`, `ENNReal.toReal_sub_of_le`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.inter_comm`
- Mathlib.MeasureTheory (10): `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.LocallyIntegrable.indicator`, `MeasureTheory.LocallyIntegrable.locallyIntegrableOn`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_indicator_const`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.locallyIntegrable_const`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.ne'`, `le_of_not_gt`, `le_refl`, `le_top`, `le_trans`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `min_le_left`, `min_le_right`, `not_le`

The proof also uses 334 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
