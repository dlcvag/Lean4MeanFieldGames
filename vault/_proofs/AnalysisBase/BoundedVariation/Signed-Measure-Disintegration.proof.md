---
note: "Signed-Measure-Disintegration"
lean_digest: "sha256:c77f9af95897e60b500bf66b4853b47b765cbdb254256b4508fd86cf28a74bc4"
---

<!-- generated:start -->
# Proof of Disintegration of a finite signed measure on a product

The record of the Lean proof of [[Signed-Measure-Disintegration]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.exists_signed_disintegration`, in `AnalysisBase.BoundedVariation.SignedDisintegration`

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

- Mathlib.Algebra (4): `mul_neg`, `mul_one`, `sub_eq_add_neg`, `zero_apply`
- Mathlib.Analysis (3): `Real.norm_of_nonneg`, `norm_mul`, `ofReal_norm`
- Mathlib.Basic (3): `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `isEmpty_or_nonempty`
- Mathlib.Data (5): `Nat.cast_one`, `Set.mem_compl_iff`, `Set.preimage_swap_prod`, `Set.subset_univ`, `Set.univ_inter`
- Mathlib.MeasureTheory (48): `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.ennreal_ofReal`, `Measurable.ennreal_toReal`, `Measurable.ite`, `Measurable.mul`, `Measurable.stronglyMeasurable`, `MeasurableSet.prod`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.MutuallySingular.measurableSet_nullSet`, `MeasureTheory.Measure.MutuallySingular.measure_compl_nullSet`, `MeasureTheory.Measure.MutuallySingular.measure_nullSet`, `MeasureTheory.Measure.fst_map_swap`, `MeasureTheory.Measure.integrable_toReal_rnDeriv`, `MeasureTheory.Measure.integral_toReal_rnDeriv`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurable_rnDeriv`, `MeasureTheory.Measure.restrict_add`, `MeasureTheory.Measure.restrict_map`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SignedMeasure.apply_eq_posPart_real_sub_negPart_real`, `MeasureTheory.SignedMeasure.norm_le_totalVariation`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.VectorMeasure.empty`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.variation_zero`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.integral_add_measure`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_map_equiv`, `MeasureTheory.integral_zero`, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_ne_top`, `MeasureTheory.setIntegral_toReal_rnDeriv_mul`, `MeasureTheory.withDensity_const`, `MeasureTheory.withDensityᵥ_apply`, `measurable_const`, `measurable_fst`, `measurable_prodMk_left`, `measurable_swap`
- Mathlib.Order (5): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`
- Mathlib.Probability (3): `MeasureTheory.Measure.setIntegral_condKernel`, `MeasureTheory.StronglyMeasurable.integral_kernel_prod_right'`, `ProbabilityTheory.Kernel.measurable_coe`

The proof also uses 189 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
