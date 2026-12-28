---
note: "BV-Variation-Lower-Semicontinuity"
lean_digest: "sha256:f8efe164a1a412c24310ac95136e85285e25f755db812a4bd6d17e19571eca08"
---

<!-- generated:start -->
# Proof of Lower semicontinuity of variation

The record of the Lean proof of [[BV-Variation-Lower-Semicontinuity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.variation_lowerSemicontinuous`, in `AnalysisBase.BoundedVariation.VariationDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (7): `Finset.sum_const_zero`, `le_abs_self`, `mul_comm`, `mul_le_mul'`, `sub_mul`, `zero_apply`, `zero_le`
- Mathlib.Analysis (8): `ContDiff.comp`, `ContDiff.continuous_fderiv`, `Continuous.clm_apply`, `ContinuousLinearMap.contDiff`, `IsCompact.exists_bound_of_continuousOn`, `enorm_le_iff_norm_le`, `enorm_mul`, `fderiv_of_notMem_tsupport`
- Mathlib.MeasureTheory (12): `IsCompact.measurableSet`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.mul_continuousOn`, `MeasureTheory.LocallyIntegrableOn.integrableOn_compact_subset`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.tendsto_integral_of_L1`
- Mathlib.Order (11): `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.isBounded_ge_of_bot`, `Filter.isCobounded_ge_of_top`, `Filter.liminf_le_liminf`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `iSup_le`, `le_iSup`, `le_rfl`
- Mathlib.Topology (11): `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousAt.tendsto`, `ENNReal.Tendsto.const_mul`, `ENNReal.continuous_ofReal`, `Filter.Tendsto.liminf_eq`, `continuous_const`, `continuous_finsetSum`, `tendsto_const_nhds`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`, `tsupport_comp_subset`

The proof also uses 176 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
