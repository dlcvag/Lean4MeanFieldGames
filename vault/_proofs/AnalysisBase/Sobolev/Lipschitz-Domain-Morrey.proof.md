---
note: "Lipschitz-Domain-Morrey"
lean_digest: "sha256:2575ac126bee623da1db768e00d4ebeb612c6caed26b8822baa475fff3d3d74d"
---

<!-- generated:start -->
# Proof of Morrey's inequality on a bounded Lipschitz domain

The record of the Lean proof of [[Lipschitz-Domain-Morrey]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_holder_ae_eq_value_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzMorrey`
- `AnalysisBase.Sobolev.exists_eLpNorm_top_le_of_hasLipschitzBoundary`, in `AnalysisBase.Sobolev.LipschitzMorrey`

## Prerequisites

### Used in the statement

- [[Lipschitz-Boundary]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]

### Used only in the proof

- [[Mathlib-Lintegral]]
- [[Notation]]
- [[Sobolev-Restriction-Open-Sets]]

## Theorems used in the proof

- [[Lipschitz-Domain-Extension]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (16): `inv_nonneg`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_neg_of_pos`, `one_div_le_one_div_of_le`, `one_ne_zero`, `one_pos`, `smul_eq_mul`, `sub_nonneg`, `zero_le`
- Mathlib.Analysis (29): `AddMonoidHomClass.isometry_of_norm`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasDerivAt`, `ContinuousLinearMap.le_opENorm`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_ne_top_of_nonneg`, `HasDerivAt.deriv`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `Real.rpow_nonneg`, `TestFunction.contDiff`, `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`, `enorm_le_iff_norm_le`, `enorm_ne_top`, `finrank_euclideanSpace_fin`, `mem_ball_zero_iff`, `norm_nonneg`, `ofReal_norm`, `toReal_enorm`
- Mathlib.Basic (22): `ENNReal.coe_div`, `ENNReal.coe_natCast`, `ENNReal.coe_ne_top`, `ENNReal.coe_one`, `ENNReal.coe_sub`, `ENNReal.coe_toNNReal`, `ENNReal.coe_toReal`, `ENNReal.mul_ne_top`, `ENNReal.natCast_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.one_ne_top`, `ENNReal.toNNReal_coe`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`, `NNReal.coe_add`, `NNReal.coe_nonneg`, `NNReal.coe_one`, `Real.coe_toNNReal`
- Mathlib.Data (4): `Nat.cast_add`, `Nat.cast_one`, `Nat.cast_zero`, `Set.subset_univ`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (35): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `HasCompactSupport.enorm_le_lintegral_Ici_deriv`, `IsOpen.measure_pos`, `MeasurableEquiv.funUnique_symm_apply`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.antitone`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.eLpNormEssSup_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.eLpNorm_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_ne_top`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.volume_preserving_funUnique`, `PiLp.volume_preserving_toLp`, `Topology.IsClosedEmbedding.measurableEmbedding`
- Mathlib.Order (22): `Eq.le`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_of_lt_of_le`, `lt_of_not_ge`, `ne_top_of_le_ne_top`, `not_le`, `not_lt`, `subset_rfl`
- Mathlib.Topology (22): `Bornology.IsBounded.subset_ball`, `BoundedContinuousFunction.norm_coe_le_norm`, `Continuous.abs`, `HasCompactSupport.comp_isClosedEmbedding`, `HolderWith.dist_le`, `Isometry.isClosedEmbedding`, `MemHolder.holderWith`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `Real.dist_eq`, `closure_mono`, `continuousOn_univ`, `continuous_const`, `dist_nonneg`, `isOpen_lt`, `isOpen_univ`, `subset_closure`, `subset_tsupport`
- TauCeti.Analysis (16): `TauCeti.HolderSpace.memHolder`, `TauCeti.HolderSpace.nnHolderNorm_le`, `TauCeti.HolderSpace.norm_toBoundedContinuousFunction_le`, `TauCeti.HolderSpace.toBoundedContinuousFunction_apply`, `TauCeti.W1p.ae_eq_preciseRepresentative`, `TauCeti.W1p.coe_ofExponentLE`, `TauCeti.W1p.continuousOn_preciseRepresentative`, `TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction`, `TauCeti.W1p.exists_dist_preciseRepresentative_le`, `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`, `TauCeti.W1p.norm_gradient_le`, `TauCeti.W1p.norm_value_le`, `TauCeti.W1p.toReal_eLpNorm_gradient_mono`, `TauCeti.W1p.value_ae_eq_morreyEmbedding`, `TauCeti.W1p.value_ofExponentLE_ae`, `TauCeti.W1p.value_restrictL_ae`

The proof also uses 429 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
