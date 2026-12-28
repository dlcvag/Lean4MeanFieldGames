---
note: "Porretta-Polynomial-Cross-Estimate"
lean_digest: "sha256:67dc3a16f35b8293e43777d13bc872b19bdf65ee449da996fe62df9808d03607"
---

<!-- generated:start -->
# Proof of Polynomial Porretta cross-estimate

The record of the Lean proof of [[Porretta-Polynomial-Cross-Estimate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `MFG.Weak.porretta_polynomial_cross_estimate`, in `MFG.Weak.CrossEstimates`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[Porretta-Reorganized-Cross-Identity]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (66): `Even.pow_nonneg`, `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_neg_distrib`, `Finset.sum_nonneg`, `Int.floor_le`, `Int.lt_floor_add_one`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Right.add_pos_of_nonneg_of_pos`, `abs_lt`, `abs_nonneg`, `abs_of_neg`, `abs_of_pos`, `abs_sub_le_iff`, `add_apply`, `add_nonneg`, `add_zero`, `div_le_div_of_nonneg_left`, `div_le_div_of_nonneg_right`, `div_nonneg`, `div_one`, `div_pos`, `even_two_mul`, `inv_nonneg`, `le_abs_self`, `le_of_mul_le_mul_left`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `neg_eq_zero`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_le_pow_left₀`, `pow_one`, `smul_apply`, `smul_eq_mul`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `sub_neg`, `sub_nonneg`, `sub_nonneg_of_le`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`, `zero_pow`, `zero_smul`, `zero_sub`
- Mathlib.Analysis (70): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `ContDiff.rpow_const_of_ne`, `ContDiff.sub`, `ContDiffBump.contDiff`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `Continuous.clm_apply`, `Continuous.norm`, `Continuous.rpow_const`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `Filter.EventuallyEq.deriv`, `HasDerivAt.add`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.const_mul`, `HasDerivAt.continuousAt`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasDerivAt.tendsto_slope_zero_right`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `IsLocalMin.hasDerivAt_eq_zero`, `Real.continuous_rpow_const`, `Real.deriv_rpow_const`, `Real.deriv_rpow_const'`, `Real.norm_eq_abs`, `Real.one_le_rpow`, `Real.one_rpow`, `Real.rpow_add_one`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_nonpos`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `contDiff_const`, `contDiff_id`, `convex_Ico`, `convex_Ioo`, `deriv_const`, `deriv_const_mul_field`, `deriv_id`, `fderiv_comp_add_right`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pi`, `hasFDerivAt_const`, `hasFDerivAt_id`, `strictAntiOn_of_deriv_neg`
- Mathlib.Basic (4): `ENNReal.ofReal_one`, `ENNReal.one_lt_top`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_one`
- Mathlib.Data (19): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Finset.card_fin`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.preimage_univ`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.measure_preimage`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (46): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.preimage`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasurableSet.univ_pi'`, `MeasureTheory.Integrable.integral_prod_left`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.real.eq_1`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_nonneg`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `Real.volume_Ioc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Ioc`, `measure_Ioc_lt_top`
- Mathlib.Order (35): `Filter.Eventually.of_forall`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `Set.Ioc_subset_Icc_self`, `Set.left_mem_Icc`, `Set.mem_Ioc`, `Set.mem_Ioi`, `Set.right_mem_Icc`, `eq_or_lt_of_le`, `inf_le_left`, `inf_le_right`, `le_max_left`, `le_max_of_le_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `lt_max_of_lt_left`, `lt_min`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_right`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`
- Mathlib.Topology (41): `Continuous.add`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.finInsertNth`, `Continuous.fun_neg`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.max`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.smul`, `Continuous.snd`, `Continuous.sub`, `Continuous.sup`, `ContinuousAt.continuousWithinAt`, `ContinuousLinearEquiv.continuous`, `Filter.EventuallyEq.eq_of_nhds`, `Ioo_mem_nhds`, `IsCompact.bddAbove_image`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.prod`, `Metric.eventually_nhds_iff`, `Metric.mem_closedBall`, `Real.dist_eq`, `continuous_add`, `continuous_const`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_mul`, `continuous_snd`, `eventually_nhdsWithin_iff`, `gt_mem_nhds`, `interior_Ico`, `interior_Ioo`, `isCompact_univ_pi`

The proof also uses 630 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
