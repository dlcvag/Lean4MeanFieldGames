---
note: "Box-Higher-Order-Reflection-C1"
lean_digest: "sha256:d30e7effe8850cf732540230943643d903deea20f938f5a2ef870fc4d513b5cb"
---

<!-- generated:start -->
# Proof of Higher-order C¹ reflection across a box face

The record of the Lean proof of [[Box-Higher-Order-Reflection-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_higher_order_reflection_c1`, in `AnalysisBase.Sobolev.BoxReflection`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (47): `Finset.mul_prod_erase`, `Finset.mul_sum`, `Finset.prod_congr`, `Finset.prod_eq_zero`, `Finset.sum_congr`, `Finset.sum_le_sum`, `Finset.univ_sum_single`, `Pi.add_apply`, `Pi.single_congr`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_one`, `add_apply`, `add_le_add`, `add_nonneg`, `add_smul`, `add_zero`, `div_le_self`, `div_zero`, `inv_mul_cancel₀`, `inv_neg`, `inv_one`, `ite_mul`, `le_add_of_nonneg_left`, `le_add_of_nonneg_right`, `le_zero_iff`, `map_sum`, `mul_add`, `mul_assoc`, `mul_inv_cancel₀`, `mul_le_mul'`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `neg_mul`, `one_div`, `one_mul`, `one_smul`, `pow_one`, `smul_apply`, `smul_eq_mul`, `smul_smul`, `two_smul`, `zero_le_one`
- Mathlib.Analysis (39): `Asymptotics.IsBigO.of_bound`, `Asymptotics.IsBigO.trans_isLittleO`, `Asymptotics.IsLittleO.add`, `Asymptotics.IsLittleO.norm_left`, `Asymptotics.isLittleO_norm_left`, `ContDiff.add`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiffAt.add`, `ContDiffAt.comp`, `ContDiffAt.congr_of_eventuallyEq`, `ContDiffAt.const_smul`, `ContDiffAt.continuousAt`, `ContDiffAt.continuousAt_fderiv`, `ContDiffAt.differentiableAt`, `ContDiffAt.eventually`, `ContinuousAt.clm_apply`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_le_rpow_of_exponent_le`, `ENNReal.rpow_one`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_of_eventuallyEq`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `Real.enorm_eq_ofReal`, `Real.norm_of_nonneg`, `contDiffAt_one_iff`, `contDiff_const`, `hasFDerivAt_const`, `hasFDerivAt_iff_isLittleO`, `norm_add_le`, `norm_mul`, `norm_nonneg`, `tendsto_iff_norm_sub_tendsto_zero`
- Mathlib.Basic (5): `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.toReal_inv`, `ENNReal.toReal_mono`
- Mathlib.Data (7): `Finset.mem_univ`, `Finset.ne_of_mem_erase`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_preimage`, `Set.mem_univ_pi`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (3): `Function.update_congr`, `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (40): `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `Measurable.aemeasurable`, `Measurable.ite`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.univ_pi`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.smul_measure`, `MeasureTheory.Measure.map_add`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.map_congr`, `MeasureTheory.Measure.map_id`, `MeasureTheory.Measure.map_mono`, `MeasureTheory.Measure.pi_eq`, `MeasureTheory.Measure.restrict_map`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_smul`, `MeasureTheory.Measure.restrict_union₀`, `MeasureTheory.Measure.smul_apply`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.compl_mem_ae_iff`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_map_measure`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.eLpNorm_smul_measure_of_ne_zero`, `MeasureTheory.measure_mono`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_preimage_add`, `MeasureTheory.volume_pi_pi`, `Real.volume_preimage_mul_left`, `measurableSet_Icc`, `measurableSet_lt`, `measurable_const`, `measurable_id`, `measurable_pi_apply`
- Mathlib.Order (24): `Eq.le`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.inter_mem`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `Pi.le_def`, `Set.mem_Icc`, `ge_of_eq`, `le_antisymm`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_of_le_of_ne`, `lt_or_gt_of_ne`, `lt_trichotomy`, `ne_of_lt`, `not_lt`, `not_lt_of_gt`
- Mathlib.Topology (15): `ContinuousAt.congr_of_eventuallyEq`, `ContinuousAt.continuousWithinAt`, `ContinuousAt.eq_1`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.single_apply`, `ContinuousOn.continuousAt`, `Filter.Tendsto.add`, `IsOpen.mem_nhds`, `continuousAt_const`, `continuous_apply`, `continuous_const`, `isOpen_lt`, `mem_nhds_iff`, `squeeze_zero`

The proof also uses 432 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
