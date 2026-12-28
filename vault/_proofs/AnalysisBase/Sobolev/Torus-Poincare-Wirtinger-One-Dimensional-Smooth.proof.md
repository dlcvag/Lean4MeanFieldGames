---
note: "Torus-Poincare-Wirtinger-One-Dimensional-Smooth"
lean_digest: "sha256:73d01aae8bba293cb9f19dd337e44691343a32f156d6ef6b21a2602bb656c9b9"
---

<!-- generated:start -->
# Proof of One-dimensional Poincaré–Wirtinger inequality for smooth periodic functions

The record of the Lean proof of [[Torus-Poincare-Wirtinger-One-Dimensional-Smooth]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_one`, in `AnalysisBase.Sobolev.TorusPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `mul_one`, `neg_eq_zero`, `one_mul`, `one_smul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_zero`, `zero_add`
- Mathlib.Analysis (26): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv_one`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.differentiable_one`, `ContDiff.of_le`, `ContDiff.smul`, `Continuous.clm_apply`, `Continuous.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.one_rpow`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `PiLp.single_eq_same`, `contDiff_const`, `contDiff_id`, `fderiv_comp_add_right`, `hasDerivAt_id`, `norm_nonneg`
- Mathlib.Basic (1): `ENNReal.ofReal_one`
- Mathlib.Data (4): `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`, `zsmul_eq_mul`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Logic (2): `Equiv.injective`, `Equiv.piUnique_symm_apply`
- Mathlib.MeasureTheory (38): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.integrableOn_Icc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `MeasurableEquiv.measurable`, `MeasurableEquiv.symm_apply_apply`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_map`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.measurePreserving_piUnique`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setIntegral_mono_set`, `Real.volume_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurableSet_Ioc`, `measurable_subtype_coe`
- Mathlib.Order (10): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eventuallyLE`, `LE.le.trans`, `LT.lt.le`, `Set.Ioc_subset_Icc_self`, `Set.Ioc_subset_Ioc`, `le_min`, `max_le`
- Mathlib.Topology (8): `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `IsCompact.bddAbove_image`, `IsCompact.image`, `continuous_const`, `isCompact_univ_pi`

The proof also uses 323 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
