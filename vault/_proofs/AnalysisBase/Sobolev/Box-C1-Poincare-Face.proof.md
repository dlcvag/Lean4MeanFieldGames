---
note: "Box-C1-Poincare-Face"
lean_digest: "sha256:6f470a0186003b4370b818685dcb8cef317d1c25113bb3a30bccbc704649a14f"
---

<!-- generated:start -->
# Proof of Poincaré inequality for $C^1$ functions vanishing on a box face

The record of the Lean proof of [[Box-C1-Poincare-Face]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_poincare_face`, in `AnalysisBase.Sobolev.BoxPoincare`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]

## Theorems used in the proof

- [[Box-C1-Poincare-Face-Top]]
- [[Interval-C1-Poincare]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (10): `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `add_zero`, `mul_one`, `mul_one_div_cancel`, `one_div_mul_cancel`, `one_div_nonneg`, `one_smul`, `zero_add`, `zero_lt_one`
- Mathlib.Analysis (21): `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiff.smul`, `ContDiffAt.comp`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContinuousAt.clm_apply`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.smul_const`, `HasFDerivAt.comp_hasDerivAt`, `contDiff_const`, `contDiff_id`, `hasDerivAt_id`
- Mathlib.Basic (2): `ENNReal.toReal_mono`, `ENNReal.toReal_pos`
- Mathlib.Data (5): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (17): `AEMeasurable.lintegral_prod_right'`, `AEMeasurable.pow_const`, `AEMeasurable.prod_swap`, `ContinuousOn.aestronglyMeasurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.prod`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.lintegral_const_mul''`, `MeasureTheory.setLIntegral_congr_fun`, `MeasureTheory.setLIntegral_mono_ae'`, `MeasureTheory.setLIntegral_prod_symm`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `measurableSet_Icc`
- Mathlib.Order (6): `Filter.Eventually.of_forall`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `OrderIso.preimage_Icc`, `Set.Icc_prod_eq`
- Mathlib.Topology (9): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.comp`, `continuousAt_const`, `continuous_apply`, `continuous_fst`, `continuous_pi`, `continuous_snd`

The proof also uses 216 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
