---
note: "Interval-C1-Poincare-Top"
lean_digest: "sha256:54cb8ed98b2861103b286bf7824ea71191a014e5abe32b1b9a4c408e693a4cab"
---

<!-- generated:start -->
# Proof of L-infinity Poincaré inequality for $C^1$ functions on an interval

The record of the Lean proof of [[Interval-C1-Poincare-Top]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_c1_poincare_top`, in `AnalysisBase.Sobolev.BoxPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `add_sub_cancel`, `div_self`, `inv_le_one_of_one_le₀`, `inv_nonneg_of_nonneg`, `inv_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul_right`, `one_div`, `sub_nonneg`, `sub_self`, `sub_zero`
- Mathlib.Analysis (9): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousAt.clm_apply`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_one`, `norm_nonneg`
- Mathlib.Basic (4): `ENNReal.ofReal_zero`, `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `eq_or_ne`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (16): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.intervalIntegrable`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Icc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurableSet_Icc`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.eventuallyLE`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_self`, `Set.left_mem_Icc`, `Set.uIcc_subset_Icc`, `Set.uIoc_subset_uIcc`, `le_top`
- Mathlib.Topology (3): `ContinuousAt.continuousWithinAt`, `ContinuousOn.mono`, `continuousAt_const`

The proof also uses 183 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
