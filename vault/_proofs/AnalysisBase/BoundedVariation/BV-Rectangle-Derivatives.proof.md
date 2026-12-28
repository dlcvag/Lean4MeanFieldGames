---
note: "BV-Rectangle-Derivatives"
lean_digest: "sha256:65d17aa383855865010aa99c0a7e55a0dda2c135361c28dcf85426b581f91719"
---

<!-- generated:start -->
# Proof of Derivative measures of a BV function on a rectangle: existence and uniqueness

The record of the Lean proof of [[BV-Rectangle-Derivatives]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.exists_rectangle_bv_derivatives`, in `AnalysisBase.BoundedVariation.RectangleDerivative`
- `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_unique`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]

### Used only in the proof

- [[Notation]]
- [[BV-Derivative]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[BV-Derivative-Uniqueness-And-Mass]]
- [[BV-Finite-Derivative-Representation]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (19): `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_zero`, `le_abs_self`, `mul_le_mul'`, `mul_one`, `neg_apply`, `neg_eq_zero`, `neg_le_abs`, `neg_zero`, `one_mul`, `one_ne_zero`, `one_smul`, `sub_apply`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_self`, `sub_zero`, `zero_apply`
- Mathlib.Analysis (18): `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.opENorm_lsmul_le`, `DifferentiableAt.hasFDerivAt`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `PiLp.continuousLinearEquiv_apply`, `PiLp.enorm_apply_le`, `PiLp.proj_apply`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `Real.enorm_eq_ofReal`, `Real.norm_eq_abs`, `enorm_zero`, `ofReal_norm`
- Mathlib.Basic (4): `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_pos`, `ENNReal.one_ne_top`
- Mathlib.Data (8): `Nat.cast_zero`, `Set.inter_subset_left`, `Set.inter_subset_right`, `Set.mem_range_self`, `Set.mem_sdiff`, `Set.preimage_univ`, `Set.subset_inter`, `Set.univ_inter`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.Geometry (1): `exists_contDiff_support_eq_eq_one_iff`
- Mathlib.MeasureTheory (49): `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `IsCompact.measurableSet`, `IsOpen.measurableSet`, `MeasurableEmbedding.variation_map`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableSet.compl`, `MeasurableSet.diff`, `MeasurableSet.exists_isCompact_sdiff_lt`, `MeasurableSet.exists_isOpen_sdiff_lt`, `MeasurableSet.inter`, `MeasurableSet.univ`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.continuousLinearMap_apply_integral`, `MeasureTheory.VectorMeasure.enorm_integral_le_lintegral_enorm`, `MeasureTheory.VectorMeasure.enorm_measure_le_variation`, `MeasureTheory.VectorMeasure.ext`, `MeasureTheory.VectorMeasure.integral_eq_setToFun`, `MeasureTheory.VectorMeasure.integral_fun_sub`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_map_equiv`, `MeasureTheory.VectorMeasure.integral_neg_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.map_apply`, `MeasureTheory.VectorMeasure.of_sdiff`, `MeasureTheory.VectorMeasure.of_union`, `MeasureTheory.VectorMeasure.variation_apply_eq_zero`, `MeasureTheory.VectorMeasure.variation_le_of_forall_enorm_le`, `MeasureTheory.dominatedFinMeasAdditive_cbmApplyMeasure`, `MeasureTheory.integrable_add_measure`, `MeasureTheory.integrable_const`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_indicator`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_ne_top`, `MeasureTheory.setToFun_congr_measure_of_integrable`, `MeasureTheory.volume_preserving_finTwoArrow`, `PiLp.volume_preserving_ofLp`
- Mathlib.Order (11): `Disjoint.le_bot`, `Eq.le`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.ne'`, `Set.disjoint_sdiff_left`, `Set.inter_union_sdiff`, `disjoint_inf_sdiff`, `le_of_not_gt`, `lt_irrefl`, `lt_of_not_ge`
- Mathlib.Topology (19): `ContinuousLinearEquiv.coe_coe`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearEquiv.finTwoArrow_apply`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext_ring`, `HasCompactSupport.comp_homeomorph`, `IsCompact.exists_isOpen_closure_subset`, `IsCompact.isClosed`, `IsCompact.of_isClosed_subset`, `IsOpen.inter`, `IsOpen.mem_nhdsSet`, `IsOpen.preimage`, `IsOpen.prod`, `exists_isOpen_superset_and_isCompact_closure`, `image_eq_zero_of_notMem_tsupport`, `isClosed_closure`, `isOpen_Ioo`, `subset_closure`, `tsupport_comp_eq_preimage`

The proof also uses 428 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
