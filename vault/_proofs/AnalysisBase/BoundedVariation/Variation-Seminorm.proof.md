---
note: "Variation-Seminorm"
lean_digest: "sha256:a9c46e21c880c37b5cc4238cbccbdaf6d8b4ae093312fa3c714f1113e4398793"
---

<!-- generated:start -->
# Proof of Seminorm properties of the variation

The record of the Lean proof of [[Variation-Seminorm]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_seminorm`, in `AnalysisBase.BoundedVariation.VariationAlgebra`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_neg_distrib`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_neg`, `abs_of_nonneg`, `add_le_add`, `add_mul`, `mul_assoc`, `mul_comm`, `mul_neg`, `neg_apply`, `neg_mul`, `neg_neg`, `zero_apply`
- Mathlib.Analysis (9): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `ContDiff.neg`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `IsCompact.exists_bound_of_continuousOn`, `fderiv_neg`, `fderiv_of_notMem_tsupport`, `norm_neg`
- Mathlib.Basic (3): `ENNReal.mul_iSup`, `ENNReal.ofReal_add_le`, `ENNReal.ofReal_mul`
- Mathlib.Data (1): `Nat.cast_zero`
- Mathlib.MeasureTheory (12): `Continuous.aestronglyMeasurable`, `IsClosed.measurableSet`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.LocallyIntegrableOn.integrableOn_isCompact`, `MeasureTheory.LocallyIntegrableOn.mono_set`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`
- Mathlib.Order (9): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `LE.le.trans`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_or_gt`
- Mathlib.Topology (7): `Continuous.continuousOn`, `HasCompactSupport.neg`, `continuous_const`, `continuous_finsetSum`, `isClosed_tsupport`, `tsupport_comp_subset`, `tsupport_neg`

The proof also uses 210 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
