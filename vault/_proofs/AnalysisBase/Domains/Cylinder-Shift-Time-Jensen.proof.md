---
note: "Cylinder-Shift-Time-Jensen"
lean_digest: "sha256:2c35b6d745aef6f3107983d1ffc656439d8b87533301ffd1d35c4fda12d4a571"
---

<!-- generated:start -->
# Proof of Time-space shifts of the cylinder, time lines and Jensen in time

The record of the Lean proof of [[Cylinder-Shift-Time-Jensen]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Domains.measurePreserving_cylinderShift`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.memLp_cylinderShift`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.integrable_cylinderShift`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.aestronglyMeasurable_cylinderShift`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.integral_cylinderShift_le`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.integral_cylinderMeasure_sub_le`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.integral_cylinderMeasure_eq_sub_of_ae_zero`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.ae_ae_time_of_ae_cylinder`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.rpow_setIntegral_Ioo_le`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.rnDeriv_map_spaceShift`, in `AnalysisBase.Domains.CylinderShiftJensen`
- `AnalysisBase.Domains.singularPart_map_spaceShift_nonneg`, in `AnalysisBase.Domains.CylinderShiftJensen`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `Equiv.addRight_symm`, `add_zero`, `div_one`, `mul_comm`, `mul_one`, `neg_neg`, `neg_neg_of_pos`, `one_mul`, `one_ne_zero`, `sub_pos_of_lt`, `sub_zero`, `zero_le_one`
- Mathlib.Analysis (7): `Real.mul_rpow`, `Real.norm_of_nonneg`, `Real.one_rpow`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_nonneg`, `Real.rpow_one`
- Mathlib.Basic (4): `ENNReal.div_self`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.conjExponent`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_inter_iff`, `Set.mem_preimage`, `Set.preimage_compl`, `Set.univ_inter`
- Mathlib.Dynamics (6): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.id`, `MeasureTheory.MeasurePreserving.measure_preimage`, `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Logic (1): `Equiv.prodCongr_apply`
- Mathlib.MeasureTheory (55): `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.mk.congr_simp`, `MeasurableEquiv.refl_toEquiv`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono_measure`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable`, `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.MemLp.comp_measurePreserving`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.SignedMeasure.eq_rnDeriv`, `MeasureTheory.SignedMeasure.eq_singularPart`, `MeasureTheory.SignedMeasure.integrable_rnDeriv`, `MeasureTheory.SignedMeasure.mutuallySingular_singularPart`, `MeasureTheory.SignedMeasure.singularPart_add_withDensity_rnDeriv_eq`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.map_add`, `MeasureTheory.VectorMeasure.map_apply`, `MeasureTheory.VectorMeasure.not_measurable`, `MeasureTheory.integral_add_compl`, `MeasureTheory.integral_const`, `MeasureTheory.integral_mono_measure`, `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `MeasureTheory.integral_nonneg_of_ae`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measure_mono_null`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_norm_rpow_iff`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero`, `MeasureTheory.setIntegral_le_integral`, `MeasureTheory.withDensityᵥ_apply`, `Real.volume_Ioo`, `measurableSet_Iio`, `measurableSet_Ioi`, `measurableSet_Ioo`, `measurableSet_lt`, `measurable_const`, `measurable_fst`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `Set.mem_Iio`, `Set.mem_Ioi`, `Set.mem_Ioo`, `le_of_not_gt`, `lt_of_not_ge`, `lt_trans`, `ne_of_gt`, `not_lt`, `subset_rfl`

The proof also uses 341 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
