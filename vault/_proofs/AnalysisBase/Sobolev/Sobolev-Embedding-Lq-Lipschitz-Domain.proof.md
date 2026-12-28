---
note: "Sobolev-Embedding-Lq-Lipschitz-Domain"
lean_digest: "sha256:7bfd6677febc588e9dc80385903da3a6e3acc8598302446eaeb403a6a933e269"
---

<!-- generated:start -->
# Proof of Sobolev embeddings $W^{1,p}(\Omega)\subset L^q(\Omega)$, $q<\infty$, on a bounded Lipschitz domain

The record of the Lean proof of [[Sobolev-Embedding-Lq-Lipschitz-Domain]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.exists_eLpNorm_value_le_enorm`, in `AnalysisBase.Sobolev.LipschitzPoincareEmbedding`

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
- [[Lipschitz-Domain-Sobolev-Embedding]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (18): `add_comm`, `inv_inv`, `inv_nonneg`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_one`, `neg_neg_of_pos`, `one_div_le_one_div_of_le`, `one_ne_zero`, `one_pos`, `smul_eq_mul`, `sub_nonneg`, `tsub_add_cancel_of_le`, `tsub_le_iff_right`, `tsub_pos_of_lt`, `zero_le`, `zero_lt_two`
- Mathlib.Analysis (24): `AddMonoidHomClass.isometry_of_norm`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasDerivAt`, `ContinuousLinearMap.le_opENorm`, `ContinuousLinearMap.le_opNorm`, `DifferentiableAt.hasFDerivAt`, `ENNReal.rpow_ne_top_of_nonneg`, `HasDerivAt.deriv`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `PiLp.norm_single`, `PiLp.single_eq_same`, `TestFunction.contDiff`, `TestFunction.hasCompactSupport`, `TestFunction.tsupport_subset`, `enorm_le_iff_norm_le`, `enorm_ne_top`, `mem_ball_zero_iff`, `ofReal_norm`
- Mathlib.Basic (17): `ENNReal.coe_toNNReal`, `ENNReal.inv_le_inv`, `ENNReal.inv_le_one`, `ENNReal.inv_lt_one`, `ENNReal.inv_ne_top`, `ENNReal.inv_pos`, `ENNReal.lt_add_right`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_toReal`, `ENNReal.one_le_inv`, `ENNReal.one_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_pos`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.Dynamics (2): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (25): `Bornology.IsBounded.measure_lt_top`, `Continuous.aestronglyMeasurable`, `HasCompactSupport.enorm_le_lintegral_Ici_deriv`, `MeasurableEquiv.funUnique_symm_apply`, `MeasureTheory.Lp.antitone`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.MeasurePreserving.lintegral_comp_emb`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.ae_restrict_of_ae_restrict_of_subset`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos`, `MeasureTheory.eLpNorm_le_of_ae_enorm_bound`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`, `MeasureTheory.lintegral_mono`, `MeasureTheory.measure_ball_lt_top`, `MeasureTheory.measure_ne_top`, `MeasureTheory.setLIntegral_le_lintegral`, `MeasureTheory.volume_preserving_funUnique`, `PiLp.volume_preserving_toLp`, `Topology.IsClosedEmbedding.measurableEmbedding`
- Mathlib.Order (23): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_eq`, `le_min`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `ne_top_of_le_ne_top`, `not_lt`
- Mathlib.Topology (12): `Bornology.IsBounded.subset_ball`, `HasCompactSupport.comp_isClosedEmbedding`, `Isometry.isClosedEmbedding`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.closure_ball_subset_closedBall`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `closure_mono`, `subset_closure`, `subset_tsupport`
- TauCeti.Analysis (6): `TauCeti.W1p.coe_ofExponentLE`, `TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction`, `TauCeti.W1p.mem_w1p0Submodule_of_isCompact`, `TauCeti.W1p.norm_gradient_le`, `TauCeti.W1p.value_ofExponentLE_ae`, `TauCeti.W1p.value_restrictL_ae`

The proof also uses 406 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
