---
note: "Young-Convolution-Inequality"
lean_digest: "sha256:675c5cb6715c73cce95c22b680ea551c03351fb261e2904a21800b4fed3ae8f5"
---

<!-- generated:start -->
# Proof of Young's convolution inequality

The record of the Lean proof of [[Young-Convolution-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.young_convolution`, in `AnalysisBase.Lp.Young`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Convolution-Exists-At]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Minkowski-Integral-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (37): `Fin.prod_univ_three`, `Fin.sum_univ_three`, `Finset.prod_congr`, `Finset.sum_congr`, `add_assoc`, `add_le_add`, `add_sub_cancel`, `add_zero`, `div_lt_one`, `div_one`, `div_self`, `inv_inj`, `inv_one`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_one_div`, `mul_one_div_cancel`, `neg_eq_zero`, `one_div`, `one_div_le_one_div`, `one_div_le_one_div_of_le`, `one_div_mul_cancel`, `one_div_mul_eq_div`, `one_div_nonneg`, `one_le_div`, `one_mul`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_nonneg`, `sub_sub_cancel`, `zero_add`, `zero_le`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (12): `ContinuousLinearMap.opENorm_lsmul_le`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `MeasureTheory.AEStronglyMeasurable.convolution`, `MeasureTheory.AEStronglyMeasurable.convolution_integrand_snd`, `MeasureTheory.ConvolutionExists.of_memLp_memLp`, `MeasureTheory.enorm_convolution_le`, `enorm_smul`
- Mathlib.Basic (12): `ENNReal.add_le_add_iff_left`, `ENNReal.holderConjugate_iff`, `ENNReal.inv_eq_zero`, `ENNReal.inv_le_inv`, `ENNReal.inv_ne_top`, `ENNReal.inv_top`, `ENNReal.mul_lt_top`, `ENNReal.one_ne_top`, `ENNReal.toReal_add`, `ENNReal.toReal_inv`, `ENNReal.toReal_mono`, `ENNReal.toReal_one`
- Mathlib.Data (3): `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.LinearAlgebra (1): `Matrix.cons_val'`
- Mathlib.MeasureTheory (33): `AEMeasurable.ae_eq_mk`, `AEMeasurable.measurable_mk`, `ENNReal.lintegral_prod_norm_pow_le`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.sub`, `Measurable.sub_const`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.QuasiMeasurePreserving.ae_eq_comp`, `MeasureTheory.ae_lt_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.hasFiniteIntegral_iff_enorm`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mul_const`, `MeasureTheory.lintegral_sub_left_eq_self`, `MeasureTheory.lintegral_sub_right_eq_self`, `measurable_const`, `measurable_fst`, `measurable_id`, `measurable_snd`
- Mathlib.Order (19): `Eq.trans_le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `lt_of_lt_of_le`, `ne_of_gt`

The proof also uses 313 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
