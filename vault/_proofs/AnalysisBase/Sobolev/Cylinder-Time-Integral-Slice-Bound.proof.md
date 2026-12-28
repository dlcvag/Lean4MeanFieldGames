---
note: "Cylinder-Time-Integral-Slice-Bound"
lean_digest: "sha256:8fb3325e5d90f52133e4a2d2db7865d0e6169877187358acc7fb77ead1c6bf7a"
---

<!-- generated:start -->
# Proof of Lp bound for time integrals of cylinder functions

The record of the Lean proof of [[Cylinder-Time-Integral-Slice-Bound]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.CylinderRepresentative.eLpNorm_intervalSlice_le`, in `AnalysisBase.Sobolev.CylinderRepresentative`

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
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (9): `div_one`, `inv_nonneg`, `inv_zero`, `mul_comm`, `mul_le_mul_right`, `mul_one`, `one_div`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (7): `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_inv_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_one`, `ENNReal.rpow_rpow_inv`, `ENNReal.rpow_zero`, `enorm_neg`
- Mathlib.Basic (2): `ENNReal.toReal_pos`, `eq_or_ne`
- Mathlib.Data (2): `Set.inter_eq_left`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.MeasureTheory (35): `AEMeasurable.lintegral_prod_left`, `AEMeasurable.pow_const`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.neg`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Ioo_ae_eq_Icc`, `MeasureTheory.Measure.ae_ae_of_ae_prod`, `MeasureTheory.Measure.measurePreserving_swap`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_prod_eq_prod_univ`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_le`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_prod_symm`, `Real.volume_uIoc`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `measurableSet_uIoc`
- Mathlib.Order (13): `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Icc_subset_Icc`, `Set.uIoc_of_ge`, `Set.uIoc_of_le`, `Set.uIoc_subset_uIcc`, `le_min`, `le_total`, `max_le`

The proof also uses 174 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
