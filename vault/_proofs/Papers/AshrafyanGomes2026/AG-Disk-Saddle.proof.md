---
note: "AG-Disk-Saddle"
lean_digest: "sha256:c7571c8bb7aa636a5ebbb1c4a660504e40d5438f18293722ae8cb21d7ebb0b93"
---

<!-- generated:start -->
# Proof of The saddle flow on a disk (Section 6.4)

The record of the Lean proof of [[AG-Disk-Saddle]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `CrowdCollision.hasDerivAt_saddle_trace`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.TD2_diskFamily`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.denseEnergy_diskFamily`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.denseEnergy_diskFamily_zero`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.denseEnergy_diskFamily_tc`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.intensity_diskFamily_tc`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.integral_diskFamily_mul_diskKernel`, in `Papers.AshrafyanGomes2026.Disk`
- `CrowdCollision.diskFamily_mem_classA`, in `Papers.AshrafyanGomes2026.DiskSaddle`
- `CrowdCollision.diskSaddle_not_minimizer`, in `Papers.AshrafyanGomes2026.DiskSaddle`

## Prerequisites

### Used in the statement

- [[AG-Partial-Derivatives]]
- [[Mathlib-Integral]]
- [[AG-TD2-Pairing]]
- [[AG-Test-Function]]
- [[AG-TD2-Density]]
- [[AG-Weak-Gradient]]
- [[AG-W11]]
- [[AG-W110]]
- [[AG-Class-A]]
- [[AG-TD2-Variation]]
- [[AG-Class-B]]
- [[AG-TD2-Pointwise]]
- [[AG-Collision-Intensity]]
- [[AG-Saddle-Disk]]

### Used only in the proof

- [[Notation]]
- [[AG-Disk-Generator]]
- [[AG-Euclidean-Disk]]
- [[AG-Plane]]
- [[AG-TD2-Measure]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

- [[AG-Energy-Reading]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (62): `Even.pow_nonneg`, `Function.support_fun_zero`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_zero`, `add_le_add`, `add_nonneg`, `add_pos'`, `add_zero`, `div_le_iff₀`, `div_lt_iff_of_neg`, `div_lt_iff₀`, `div_lt_one`, `div_one`, `div_pos`, `div_pow`, `even_two_mul`, `exists_nat_gt`, `inv_pos_of_pos`, `le_div_iff₀`, `mul_comm`, `mul_div_assoc`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_of_le_one_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_div`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_sq`, `one_mul`, `one_ne_zero`, `pow_one`, `pow_pos`, `smul_apply`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_neg_eq_add`, `sub_self`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_pow`
- Mathlib.Analysis (90): `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fderiv_right`, `ContDiff.fst`, `ContDiff.mul`, `ContDiff.neg`, `ContDiff.pow`, `ContDiff.snd`, `ContDiff.sub`, `ContDiffAt.isSymmSndFDerivAt`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `Differentiable.const_mul`, `Differentiable.const_sub`, `Differentiable.fst`, `Differentiable.fun_add`, `Differentiable.fun_mul`, `Differentiable.fun_pow`, `Differentiable.fun_sub`, `Differentiable.snd`, `DifferentiableAt.const_mul`, `DifferentiableAt.fst`, `DifferentiableAt.fun_add`, `DifferentiableAt.fun_mul`, `DifferentiableAt.fun_pow`, `DifferentiableAt.fun_sub`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.snd`, `Filter.EventuallyEq.deriv_eq`, `Filter.EventuallyEq.fderiv_eq`, `HasCompactSupport.fderiv_apply`, `HasDerivAt.add`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_deriv`, `HasDerivAt.const_mul`, `HasDerivAt.div_const`, `HasDerivAt.mul`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.sub`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.fderiv`, `IsCompact.exists_bound_of_continuousOn`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`, `Real.cos_two_mul'`, `Real.hasDerivAt_cos`, `Real.hasDerivAt_sin`, `Real.norm_of_nonneg`, `Real.pi_pos`, `Real.sin_sq_add_cos_sq`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `Real.sq_sqrt`, `Real.sqrt_lt_sqrt`, `Real.sqrt_pos_of_pos`, `Real.sqrt_sq`, `Real.sqrt_sq_eq_abs`, `contDiff_const`, `contDiff_id`, `contDiff_infty`, `contDiff_infty_iff_fderiv`, `deriv_const'`, `differentiableAt_const`, `differentiableAt_id`, `differentiable_id`, `fderiv_clm_apply`, `fderiv_fun_const`, `fderiv_fun_mul`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_pow`, `integral_comp_polarCoord_symm`, `integral_id`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `minSmoothness_of_isRCLikeNormedField`, `polarCoord_symm_apply`, `polarCoord_target`, `tsupport_fderiv_apply_subset`
- Mathlib.Basic (6): `ENNReal.mul_top`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_ne_top`, `ENNReal.toReal_ofReal`, `not_and_or`
- Mathlib.Data (7): `Nat.abs_ofNat`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_setOf_eq`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.id`
- Mathlib.MeasureTheory (41): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.intervalIntegrable`, `ContinuousOn.integrableOn_compact`, `IsOpen.measurableSet`, `MeasurableEquiv.measurableEmbedding`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.IntegrableOn.locallyIntegrableOn`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.Measure.measurePreserving_neg`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_restrict`, `MeasureTheory.Measure.volume_eq_prod`, `MeasureTheory.MeasurePreserving.prod`, `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.integral_Ioc_eq_integral_Ioo`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_prod_mul`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `Real.volume_Ioo`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_of_le`, `measurableSet_Iio`
- Mathlib.Order (23): `Filter.Eventually.of_forall`, `Filter.Tendsto.congr'`, `Filter.eventually_ge_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.not_gt`, `LE.le.trans`, `LT.lt.le`, `Set.Iio_inter_Ioi`, `Set.mem_Ioi`, `Set.uIcc_of_le`, `iInf₂_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_le`, `ne_of_gt`, `not_le`, `not_lt`, `top_le_iff`
- Mathlib.Topology (46): `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousLinearMap.add_apply`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_zero`, `ContinuousLinearMap.smul_apply`, `Filter.Eventually.self_of_nhds`, `HasCompactSupport.intro`, `HasCompactSupport.mul_left`, `HasCompactSupport.mul_right`, `HasCompactSupport.zero`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.closure_eq`, `IsOpen.mem_nhds`, `Metric.isBounded_closedBall`, `Metric.isCompact_of_isClosed_isBounded`, `Metric.mem_closedBall`, `Prod.dist_eq`, `Real.dist_eq`, `closure_minimal`, `continuous_add`, `continuous_const`, `continuous_id`, `continuous_id'`, `continuous_mul`, `image_eq_zero_of_notMem_tsupport`, `isClosed_le`, `isClosed_tsupport`, `isOpen_lt`, `subset_closure`, `tendsto_const_nhds`, `tsupport_mul_subset_left`

The proof also uses 601 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
