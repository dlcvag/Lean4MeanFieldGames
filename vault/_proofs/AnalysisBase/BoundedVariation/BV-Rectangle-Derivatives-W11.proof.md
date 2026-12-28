---
note: "BV-Rectangle-Derivatives-W11"
lean_digest: "sha256:1bb52500b1b9bfd5b66567eb613a0b81b796efcdc0c5bb71c85116276562a6d3"
---

<!-- generated:start -->
# Proof of W^{1,1} functions on a rectangle are BV, with absolutely continuous derivative measures

The record of the Lean proof of [[BV-Rectangle-Derivatives-W11]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.rectangle_bv_derivatives_of_weakDeriv`, in `AnalysisBase.BoundedVariation.RectangleDerivative`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]

## Theorems used in the proof

- [[BV-Rectangle-Derivatives]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (8): `Fin.sum_univ_two`, `add_le_add`, `mul_comm`, `mul_le_mul'`, `mul_one`, `neg_le_abs`, `one_ne_zero`, `sub_eq_add_neg`
- Mathlib.Analysis (20): `Bornology.IsBounded.exists_norm_le`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `Continuous.clm_apply`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.fderiv_apply`, `HasFDerivAt.comp`, `HasFDerivAt.fderiv`, `PiLp.continuousLinearEquiv_apply`, `PiLp.norm_apply_le`, `PiLp.single_eq_of_ne`, `PiLp.single_eq_same`, `enorm_mul`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (8): `ENNReal.add_lt_top`, `ENNReal.ofReal_add`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_of_nonpos`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_zero`
- Mathlib.Data (3): `Disjoint.inter_eq`, `Nat.cast_zero`, `Set.mem_range_self`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.restrict_preimage`
- Mathlib.MeasureTheory (39): `AEMeasurable.ennreal_ofReal`, `Continuous.aestronglyMeasurable`, `IsOpen.measurableSet`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.IntegrableOn.congr_fun`, `MeasureTheory.IntegrableOn.eq_1`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.VectorMeasure.Integrable.sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integrable_add_measure`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isFiniteMeasure_withDensity_ofReal`, `MeasureTheory.lintegral_mono`, `MeasureTheory.volume_preserving_finTwoArrow`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensityᵥ_apply`, `MeasureTheory.withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part`, `PiLp.volume_preserving_ofLp`, `integral_withDensity_eq_integral_toReal_smul₀`
- Mathlib.Order (11): `Filter.Eventually.filter_mono`, `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `iSup_le`, `le_of_not_gt`, `le_rfl`, `max_eq_left`, `max_eq_right`
- Mathlib.Topology (15): `ContinuousLinearEquiv.apply_symm_apply`, `ContinuousLinearEquiv.coe_coe`, `ContinuousLinearEquiv.finTwoArrow_apply`, `ContinuousLinearEquiv.symm_apply_apply`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext_ring`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.comp_left`, `HasCompactSupport.isCompact_range`, `IsCompact.isBounded`, `IsOpen.prod`, `continuous_const`, `isOpen_Ioo`, `tsupport_comp_eq_preimage`, `tsupport_comp_subset`

The proof also uses 376 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
