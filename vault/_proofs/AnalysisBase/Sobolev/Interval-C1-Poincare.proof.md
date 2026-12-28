---
note: "Interval-C1-Poincare"
lean_digest: "sha256:7e17089a488d150dd597b559b02151a05038940137315e51c34e0d9c5ac3ca97"
---

<!-- generated:start -->
# Proof of Poincaré inequality for $C^1$ functions on an interval

The record of the Lean proof of [[Interval-C1-Poincare]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.interval_c1_poincare`, in `AnalysisBase.Sobolev.BoxPoincare`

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

- Mathlib.Algebra (11): `add_sub_cancel`, `div_self`, `inv_le_one_of_one_le₀`, `inv_nonneg_of_nonneg`, `inv_zero`, `mul_assoc`, `mul_comm`, `mul_le_mul_right`, `one_div`, `sub_nonneg`, `sub_zero`
- Mathlib.Analysis (9): `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousAt.clm_apply`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_one`, `norm_nonneg`
- Mathlib.Basic (3): `ENNReal.toReal_mono`, `ENNReal.toReal_nonneg`, `eq_or_ne`
- Mathlib.Data (3): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.MeasureTheory (14): `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.intervalIntegrable`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Icc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurableSet_Icc`
- Mathlib.Order (8): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `Set.left_mem_Icc`, `Set.uIcc_subset_Icc`, `Set.uIoc_subset_uIcc`
- Mathlib.Topology (3): `ContinuousAt.continuousWithinAt`, `ContinuousOn.mono`, `continuousAt_const`

The proof also uses 177 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
