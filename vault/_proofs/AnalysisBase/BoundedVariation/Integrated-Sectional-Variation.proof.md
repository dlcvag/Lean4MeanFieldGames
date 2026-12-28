---
note: "Integrated-Sectional-Variation"
lean_digest: "sha256:91a927de65f3a420e41d58fbfaa5fc475ad8431bdc4500042378e79ba7a3563b"
---

<!-- generated:start -->
# Proof of Integrated sectional variation

The record of the Lean proof of [[Integrated-Sectional-Variation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.sectional_variation_eq`, in `AnalysisBase.BoundedVariation.SectionalBridge`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Torus-Measure]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `le_add_left`, `le_add_right`, `mul_assoc`, `mul_le_mul_right`, `mul_one`, `neg_eq_zero`, `one_mul`, `sub_eq_zero_of_eq`
- Mathlib.Basic (5): `ENNReal.add_ne_top`, `ENNReal.inv_mul_cancel`, `ENNReal.mul_inv_cancel`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_add`
- Mathlib.Data (5): `Nat.cast_one`, `Nat.cast_zero`, `Set.preimage_swap_prod`, `Set.subset_univ`, `Set.univ_prod_univ`
- Mathlib.MeasureTheory (43): `AEMeasurable.restrict`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.div_const`, `Measurable.ennreal_ofReal`, `Measurable.ennreal_toReal`, `Measurable.fun_inv`, `Measurable.fun_mul`, `Measurable.sub`, `MeasurableEmbedding.variation_map`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.JordanDecomposition.toJordanDecomposition_toSignedMeasure`, `MeasureTheory.Measure.MutuallySingular.smul`, `MeasureTheory.Measure.MutuallySingular.symm`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurable_of_measurable_coe`, `MeasureTheory.Measure.toSignedMeasure_sub_apply`, `MeasureTheory.SignedMeasure.apply_eq_posPart_real_sub_negPart_real`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.ext_of_generateFrom`, `MeasureTheory.VectorMeasure.map_apply`, `MeasureTheory.integrable_toReal_of_lintegral_ne_top`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_toReal`, `MeasureTheory.isFiniteMeasure_withDensity`, `MeasureTheory.lintegral_add_left`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul`, `generateFrom_prod`, `isPiSystem_prod`, `measurable_const`, `measurable_swap`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.ne`, `le_rfl`, `ne_top_of_le_ne_top`
- Mathlib.Probability (3): `MeasureTheory.Measure.MutuallySingular.compProd_of_right`, `MeasureTheory.Measure.compProd_apply_prod`, `ProbabilityTheory.Kernel.measurable_coe`

The proof also uses 297 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
