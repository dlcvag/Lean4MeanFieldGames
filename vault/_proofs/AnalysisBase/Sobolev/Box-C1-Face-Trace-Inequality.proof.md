---
note: "Box-C1-Face-Trace-Inequality"
lean_digest: "sha256:4a0669baa90920cbc029a990cb8b8f33584ce44d9d07cd0875fd203bbb96348e"
---

<!-- generated:start -->
# Proof of Coordinate-face trace inequality for C1 functions on a box

The record of the Lean proof of [[Box-C1-Face-Trace-Inequality]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_face_trace_le`, in `AnalysisBase.Sobolev.BoxTrace`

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

- [[Box-C1-Face-Trace-Inequality-Top]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Pi.add_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_add_le`, `abs_neg`, `abs_nonneg`, `abs_of_pos`, `abs_sub_comm`, `add_le_add`, `add_le_add_right`, `add_nonneg`, `div_eq_inv_mul`, `div_one`, `inv_mul_cancel_left₀`, `inv_nonneg`, `inv_zero`, `le_div_iff₀'`, `max_sub_min_eq_abs`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul_right`, `mul_nonneg`, `neg_eq_zero`, `one_div`, `one_mul`, `one_ne_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_zero`, `zero_lt_one`
- Mathlib.Analysis (23): `ContDiffAt.continuousAt`, `ContDiffAt.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `ENNReal.inv_rpow`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_inv_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_one`, `ENNReal.rpow_rpow_inv`, `ENNReal.rpow_sub`, `ENNReal.rpow_zero`, `HasDerivAt.congr_simp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `Real.enorm_abs`, `Real.enorm_eq_ofReal`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `contDiffAt_one_iff`, `enorm_ne_top`, `hasDerivAt_const`, `hasDerivAt_id'`, `hasDerivAt_pi`
- Mathlib.Basic (7): `ENNReal.div_eq_inv_mul`, `ENNReal.inv_mul_cancel`, `ENNReal.ofReal_inv_of_pos`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_pos`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`
- Mathlib.Data (5): `Fin.forall_iff_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Nat.cast_zero`, `Set.univ_inter`
- Mathlib.Dynamics (3): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (44): `AEMeasurable.comp_quasiMeasurePreserving`, `AEMeasurable.lintegral_prod_left`, `AEMeasurable.pow_const`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `ContinuousOn.intervalIntegrable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.prod`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.integral_prod_right'`, `MeasureTheory.AEStronglyMeasurable.prod_swap`, `MeasureTheory.Integrable.add`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integral_Icc_eq_integral_Ioc`, `MeasureTheory.integral_add`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.lintegral_mono_ae`, `MeasureTheory.lintegral_mono_set`, `MeasureTheory.lintegral_prod_symm`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_mono_on`, `MeasureTheory.setIntegral_mono_set`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `Real.volume_Icc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_ge`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_uIcc`
- Mathlib.Order (18): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.eventually_of_mem`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `OrderIso.preimage_Icc`, `Pi.le_def`, `Set.Icc_prod_eq`, `Set.left_mem_Icc`, `Set.mem_Icc`, `Set.right_mem_Icc`, `Set.uIcc_of_ge`, `Set.uIcc_of_le`, `Set.uIcc_subset_Icc`, `le_of_eq`, `le_total`
- Mathlib.Topology (15): `Continuous.comp`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `ContinuousAt.congr`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.abs`, `ContinuousOn.comp`, `ContinuousOn.continuousAt`, `ContinuousOn.mono`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_pi_iff`, `continuous_snd`

The proof also uses 346 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
