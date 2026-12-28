---
note: "Poincare-Bounded-Support-C1"
lean_digest: "sha256:5de1ec1511a33383f3d01db49a7b3f13977eb87224dc8aaf731a11939fe78857"
---

<!-- generated:start -->
# Proof of Poincaré inequality for $C^1$ functions compactly supported in a bounded open set

The record of the Lean proof of [[Poincare-Bounded-Support-C1]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.poincare_bounded_support_c1`, in `AnalysisBase.Sobolev.SobolevInequalitiesC1`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (29): `Function.mem_support`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_of_nonneg`, `abs_sub_le_iff`, `add_sub_cancel`, `add_sub_cancel_left`, `div_le_one_of_le₀`, `div_one`, `div_pos`, `div_self`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_nonneg`, `mul_one`, `mul_one_div_cancel`, `neg_neg_of_pos`, `one_div`, `one_div_mul_cancel`, `one_mul`, `one_ne_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (34): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.norm`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.le_opENorm`, `ContinuousOn.enorm`, `ContinuousWithinAt.enorm`, `Convex.norm_image_sub_le_of_norm_fderiv_le`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_add_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.zero_rpow_of_pos`, `EuclideanSpace.orthonormal_single`, `HasDerivAt.deriv`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.norm_apply_le`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `contDiff_update`, `convex_univ`, `enorm_norm`, `enorm_zero`, `fderiv_of_notMem_tsupport`, `hasDerivAt_update`, `norm_neg`, `norm_smul`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (14): `ENNReal.mul_top`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toReal_le_toReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_one`, `ENNReal.toReal_pos`, `eq_or_ne`
- Mathlib.Data (7): `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_empty_or_nonempty`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Logic (1): `Function.update_self`
- Mathlib.MeasureTheory (33): `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `HasCompactSupport.enorm_le_lintegral_Ici_deriv`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `Measurable.const_mul`, `Measurable.enorm`, `Measurable.pow_const`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.ae_iff`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_comp_measurePreserving`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_measure_zero`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_indicator_const`, `MeasureTheory.lintegral_le_of_lmarginal_le`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_mono'`, `MeasureTheory.lmarginal_singleton`, `MeasureTheory.measure_mono_null`, `PiLp.volume_preserving_toLp`, `Real.volume_Icc`, `measurableSet_Icc`
- Mathlib.Order (15): `Filter.Eventually.of_forall`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_trans`, `lt_of_lt_of_le`, `ne_of_gt`, `not_le`
- Mathlib.Topology (20): `Continuous.comp`, `Continuous.continuousOn`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.comp_isClosedEmbedding`, `IsClosed.closure_eq`, `Metric.diam_nonneg`, `Metric.dist_le_diam_of_mem`, `continuousWithinAt_const`, `image_eq_zero_of_notMem_tsupport`, `interior_subset`, `interior_univ`, `isClosedEmbedding_update`, `isOpen_Ioi`, `isOpen_interior`, `subset_tsupport`

The proof also uses 408 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
