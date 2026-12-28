---
note: "Elliptic-Interior-W2p-Estimate-ContinuousOn"
lean_digest: "sha256:70938ec0a879ccb6ea181d9a48209132aede58a3ec46dec9f193be842c16dc77"
---

<!-- generated:start -->
# Proof of Interior W^{2,p} estimate with continuous leading coefficients

The record of the Lean proof of [[Elliptic-Interior-W2p-Estimate-ContinuousOn]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.Elliptic.interior_w2p_estimate_of_continuousOn`, in `PDEBase.Elliptic.W2pContinuousCoefficients`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Sobolev-Spaces-Open-Sets]]
- [[Sobolev-Restriction-Open-Subset]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (83): `Even.pow_nonneg`, `Finset.single_le_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.add_apply`, `Pi.smul_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_div`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_zero`, `add_le_add`, `add_nonneg`, `add_pos_of_pos_of_nonneg`, `add_zero`, `div_le_div_iff₀`, `div_le_one`, `div_nonneg`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `half_lt_self`, `half_pos`, `inv_mul_eq_div`, `inv_nonneg`, `inv_pow`, `map_neg`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_right_comm`, `neg_apply`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `neg_smul`, `nsmul_eq_mul`, `one_div`, `one_div_nonneg`, `one_le_div`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_pos`, `smul_apply`, `smul_eq_mul`, `smul_neg`, `smul_zero`, `sq_le_sq₀`, `sq_nonneg`, `sq_pos_of_pos`, `sub_apply`, `sub_eq_zero_of_eq`, `sub_pos`, `sub_pos_of_lt`, `two_pos`, `zero_le_one`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (44): `ContDiff.comp`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.differentiable`, `ContDiff.norm_sq`, `ContDiff.sub`, `ContinuousLinearMap.norm_id_le`, `ContinuousLinearMap.norm_smulRight_apply`, `DifferentiableAt.hasDerivAt`, `Filter.EventuallyEq.deriv_eq`, `HasDerivAt.comp_hasFDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_smul`, `HasFDerivAt.fderiv`, `HasFDerivAt.norm_sq`, `HasFDerivAt.smul`, `HasFDerivAt.sub`, `HasFDerivAt.sub_const`, `HasGradientAt.congr_of_eventuallyEq`, `HasGradientAt.gradient`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `abs_real_inner_le_norm`, `contDiff_const`, `contDiff_id`, `contDiff_infty_iff_deriv`, `deriv_const'`, `dist_eq_norm`, `finrank_euclideanSpace_fin`, `hasFDerivAt_const`, `hasFDerivAt_id`, `hasGradientAt_const`, `hasGradientAt_iff_hasFDerivAt`, `innerSL_apply_norm`, `norm_add_le`, `norm_nonneg`, `norm_smul`, `norm_sub_le`, `norm_zero`
- Mathlib.Basic (5): `ENNReal.sum_ne_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_sum`, `NNReal.coe_nonneg`, `SetLike.coe_subset_coe`
- Mathlib.Data (9): `Finset.inf'_le`, `Finset.le_sup'`, `Finset.lt_inf'_iff`, `Finset.mem_univ`, `Matrix.matrix_eq_sum_single`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_iUnion₂`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Matrix.ext`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (42): `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.memLp_top_of_hasCompactSupport`, `ContinuousOn.aestronglyMeasurable`, `Finset.aestronglyMeasurable_fun_sum`, `IsOpen.measurableSet`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.inner`, `MeasureTheory.AEStronglyMeasurable.mono_measure`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.prodMk`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.eLpNorm_lt_top`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_le_norm_of_ae_le`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.restrict_mono`, `MeasureTheory.Measure.restrict_restrict_of_subset`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.norm`, `MeasureTheory.MemLp.of_le_mul`, `MeasureTheory.MemLp.smul`, `MeasureTheory.MemLp.sub`, `MeasureTheory.ae_mono`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_mono_ae`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_mono_real`, `MeasureTheory.eLpNorm_norm`, `MeasureTheory.eLpNorm_sum_le`, `MeasureTheory.toReal_eLpNorm`
- Mathlib.Order (30): `Filter.Eventually.filter_mono`, `Filter.EventuallyEq.filter_mono`, `Filter.EventuallyEq.symm`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.trans`, `LT.lt.trans_le`, `Set.mem_Ici`, `Set.mem_Iic`, `csSup_le`, `le_csSup`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_min`, `lt_of_not_ge`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (44): `Continuous.abs`, `Continuous.comp_continuousOn`, `Continuous.continuousOn`, `Continuous.matrix_elem`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.zero_smulRight`, `ContinuousOn.abs`, `ContinuousOn.mono`, `HasCompactSupport.of_support_subset_isCompact`, `IsCompact.bddAbove_image`, `IsCompact.elim_nhds_subcover`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isCompact_cthickening`, `IsCompact.of_isClosed_subset`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_ball`, `Metric.cthickening_mono`, `Metric.isClosed_closedBall`, `Metric.isClosed_cthickening`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.mem_thickening_iff`, `Metric.self_subset_cthickening`, `Metric.thickening_mono`, `Metric.thickening_subset_cthickening`, `Metric.uniformContinuousOn_iff`, `Set.EqOn.closure`, `TopologicalSpace.Opens.isOpen`, `closure_Iio`, `closure_Ioi`, `closure_minimal`, `continuous_const`, `continuous_id`, `dist_comm`, `isOpen_Iio`, `isOpen_Ioi`, `subset_closure`
- TauCeti.Analysis (14): `TauCeti.PDE.exists_lpNorm_smul_iteratedGradient_le_of_sum_mul_inner_eq_of_abs_sub_le`, `TauCeti.W1p.norm_le_norm_value_add_norm_gradient`, `TauCeti.Wkp.exists_mem_wkp0Submodule_value_ae_eq_mul`, `TauCeti.Wkp.iteratedGradient_one_ae_eq_of_value_ae_eq_mul`, `TauCeti.Wkp.iteratedGradient_restrictL_ae`, `TauCeti.Wkp.iteratedGradient_zero`, `TauCeti.Wkp.iteratedGradient_zero_ae_eq_of_value_ae_eq_mul`, `TauCeti.Wkp.lowerOrder_restrictL`, `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule`, `TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ`, `TauCeti.Wkp.restrictL_restrictL`, `TauCeti.Wkp.value_one`, `TauCeti.Wkp.value_restrictL_ae`, `TauCeti.Wkp.value_succ`

The proof also uses 657 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
