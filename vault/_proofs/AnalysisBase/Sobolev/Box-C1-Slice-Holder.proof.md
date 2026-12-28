---
note: "Box-C1-Slice-Holder"
lean_digest: "sha256:df9c5b644f23174aa17e1d4f19482f0e8f2d15b17d9ace5bf2f3b76cc3176f9a"
---

<!-- generated:start -->
# Proof of Lp slice-increment bound for C1 functions on a box

The record of the Lean proof of [[Box-C1-Slice-Holder]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_slice_holder`, in `AnalysisBase.Sobolev.BoxTrace`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Box-C1-Slice-Holder-Top]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (15): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_neg`, `abs_nonneg`, `abs_sub_comm`, `div_one`, `inv_nonneg`, `inv_zero`, `max_sub_min_eq_abs`, `mul_comm`, `mul_le_mul_right`, `one_div`, `one_ne_zero`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (18): `ContDiffAt.continuousAt`, `ContDiffAt.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_inv_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_one`, `ENNReal.rpow_rpow_inv`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `Real.enorm_abs`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiffAt_one_iff`, `hasDerivAt_const`, `hasDerivAt_id'`, `hasDerivAt_pi`
- Mathlib.Basic (1): `ENNReal.toReal_pos`
- Mathlib.Data (4): `Fin.forall_iff_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Set.univ_inter`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (35): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.lintegral_prod_left`, `AEMeasurable.pow_const`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.prod`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Real.volume_Icc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_uIcc`
- Mathlib.Order (16): `Filter.Eventually.mono`, `Filter.eventually_of_mem`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `OrderIso.preimage_Icc`, `Pi.le_def`, `Set.Icc_prod_eq`, `Set.mem_Icc`, `Set.uIcc_comm`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_of_eq`, `le_total`
- Mathlib.Topology (16): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.abs`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `ContinuousOn.sub`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_pi_iff`, `continuous_snd`

The proof also uses 249 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
