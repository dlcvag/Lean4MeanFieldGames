---
note: "Box-Even-Reflection"
lean_digest: "sha256:e75a45d593a3a46367e68b7804be727b4614b81cfb22d87f57f9d38aa8c2757b"
---

<!-- generated:start -->
# Proof of Even reflection across a box face

The record of the Lean proof of [[Box-Even-Reflection]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_even_reflection`, in `AnalysisBase.Sobolev.BoxReflection`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Finset.mul_prod_erase`, `Finset.prod_congr`, `Finset.prod_eq_zero`, `Finset.sum_eq_single`, `Pi.add_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_one`, `add_apply`, `add_zero`, `inv_mul_cancel₀`, `inv_neg`, `inv_one`, `ite_mul`, `le_zero_iff`, `mul_assoc`, `mul_inv_cancel₀`, `mul_one`, `neg_add_cancel`, `neg_eq_zero`, `neg_mul`, `one_div`, `one_mul`, `one_smul`, `pow_one`, `smul_apply`, `smul_eq_mul`, `smul_smul`, `sub_eq_zero_of_eq`, `sub_self`, `sub_sub_cancel`, `two_smul`, `zero_apply`
- Mathlib.Analysis (24): `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiffAt.add`, `ContDiffAt.comp`, `ContDiffAt.const_smul`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContDiffAt.mul`, `ContinuousAt.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `Real.norm_eq_abs`, `contDiff_const`, `fderiv_fun_mul`, `fderiv_zero`, `hasFDerivAt_const`
- Mathlib.Basic (3): `ENNReal.ofReal_mul`, `ENNReal.ofReal_one`, `ENNReal.toReal_inv`
- Mathlib.Data (12): `Fin.insertNth_apply_same`, `Finset.mem_univ`, `Finset.ne_of_mem_erase`, `Nat.cast_one`, `Nat.cast_zero`, `Set.countable_empty`, `Set.ext`, `Set.finite_univ`, `Set.mapsTo_preimage`, `Set.mem_preimage`, `Set.mem_univ`, `Set.mem_univ_pi`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (5): `Function.update_congr`, `Function.update_eq_self`, `Function.update_idem`, `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (47): `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.integrableOn_Icc`, `Measurable.aemeasurable`, `Measurable.ite`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi`, `MeasureTheory.AEStronglyMeasurable.add_measure`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.smul_measure`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.comp_measurable`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Measure.map_add`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.Measure.map_id`, `MeasureTheory.Measure.pi_eq`, `MeasureTheory.Measure.restrict_union₀`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_map_measure`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.eLpNorm_smul_measure_of_ne_zero`, `MeasureTheory.integral_add`, `MeasureTheory.integral_add_measure`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, `MeasureTheory.integral_map`, `MeasureTheory.integral_zero`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_preimage_add`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero`, `MeasureTheory.volume_pi_pi`, `Real.volume_preimage_mul_left`, `measurableSet_Icc`, `measurableSet_lt`, `measurable_const`, `measurable_id`, `measurable_pi_apply`
- Mathlib.Order (18): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Pi.le_def`, `Set.mem_Icc`, `Set.pi_univ_Icc`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `le_total`, `lt_irrefl`, `lt_of_le_of_ne`, `not_lt`
- Mathlib.Topology (19): `Continuous.continuousAt`, `Continuous.continuousOn`, `ContinuousAt.comp`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.single_apply`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.mul`, `IsOpen.mem_nhds`, `continuousAt_const`, `continuousOn_const`, `continuousOn_finsetSum`, `continuous_apply`, `image_eq_zero_of_notMem_tsupport`, `interior_Icc`, `interior_pi_set`, `interior_subset`, `isClosed_tsupport`

The proof also uses 382 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
