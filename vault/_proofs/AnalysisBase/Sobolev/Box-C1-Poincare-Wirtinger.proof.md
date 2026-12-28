---
note: "Box-C1-Poincare-Wirtinger"
lean_digest: "sha256:e751a3dff56611e5193b7785757d3f7b19440e1fe29d942f4014d1028be14e28"
---

<!-- generated:start -->
# Proof of Poincaré–Wirtinger inequality for $C^1$ functions on a box

The record of the Lean proof of [[Box-C1-Poincare-Wirtinger]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_poincare_wirtinger`, in `AnalysisBase.Sobolev.BoxPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (51): `Fin.sum_univ_succAbove`, `Finset.prod_congr`, `Finset.prod_eq_zero`, `Finset.single_le_sum`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Pi.single_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_of_ne'`, `Pi.single_eq_same`, `add_le_add`, `add_sub_cancel`, `add_zero`, `div_self`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_nonneg_of_nonneg`, `inv_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_inv`, `mul_le_mul`, `mul_le_mul_left`, `mul_le_mul_right`, `mul_one`, `mul_one_div_cancel`, `neg_eq_zero`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_div`, `one_div_mul_cancel`, `one_div_nonneg`, `one_mul`, `one_smul`, `pow_succ'`, `pow_zero`, `smul_eq_mul`, `sub_add_sub_cancel`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (35): `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiff.smul`, `ContDiffAt.comp`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousAt.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `ContinuousOn.norm`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.one_rpow`, `ENNReal.rpow_add_le_mul_rpow_add_rpow`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.const_add`, `HasFDerivAt.fderiv`, `contDiff_const`, `contDiff_id`, `enorm_add_le`, `enorm_zero`, `hasDerivAt_id`, `norm_nonneg`
- Mathlib.Basic (14): `ENNReal.inv_mul_cancel`, `ENNReal.inv_ne_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_zero`, `ENNReal.one_le_ofReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `Real.HolderConjugate.conjExponent`, `em`, `eq_or_ne`
- Mathlib.Data (11): `Fin.cons_succ`, `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.insertNth_zero'`, `Finset.mem_univ`, `Finset.univ_eq_empty`, `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.measure_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (77): `AEMeasurable.add`, `AEMeasurable.const_mul`, `AEMeasurable.lintegral_prod_right'`, `AEMeasurable.mono_ac`, `AEMeasurable.pow_const`, `AEMeasurable.prod_swap`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.integrableOn_compact`, `ContinuousOn.intervalIntegrable`, `ENNReal.lintegral_mul_le_Lp_mul_Lq`, `Finset.aemeasurable_fun_sum`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.prod`, `MeasureTheory.AEStronglyMeasurable.comp_fst`, `MeasureTheory.AEStronglyMeasurable.comp_snd`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.smul`, `MeasureTheory.Integrable.smul_measure`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Measure.ae_smul_measure_le`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.smul_absolutelyContinuous`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.average_zero_measure`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_le_of_ae_bound`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_add_left'`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_finsetSum'`, `MeasureTheory.lintegral_smul_measure`, `MeasureTheory.lintegral_zero_measure`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm`, `MeasureTheory.probReal_univ`, `MeasureTheory.setAverage_const`, `MeasureTheory.setAverage_eq`, `MeasureTheory.setAverage_eq'`, `MeasureTheory.setAverage_fun_sub`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_prod`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_mono_ae'`, `MeasureTheory.setLIntegral_prod`, `MeasureTheory.setLIntegral_prod_symm`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Real.volume_Icc`, `Real.volume_Icc_pi`, `aemeasurable_const`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.norm_integral_le_integral_norm_uIoc`, `measurableSet_Icc`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.eventuallyLE`, `LE.le.lt_of_ne`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans`, `LT.lt.trans_le`, `OrderIso.preimage_Icc`, `Set.Icc_prod_eq`, `Set.Icc_self`, `Set.uIcc_subset_Icc`, `Set.uIoc_subset_uIcc`, `eq_or_lt_of_le`, `le_of_not_gt`
- Mathlib.Topology (14): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.comp_apply`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.sub`, `IsCompact.prod`, `continuousAt_const`, `continuousOn_const`, `continuous_apply`, `continuous_fst`, `continuous_pi`, `continuous_snd`

The proof also uses 422 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
