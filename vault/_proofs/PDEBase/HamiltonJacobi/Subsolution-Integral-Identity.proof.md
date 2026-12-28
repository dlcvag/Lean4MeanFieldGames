---
note: "Subsolution-Integral-Identity"
lean_digest: "sha256:d12b7dcf3ba462a3ce536a0722ee69b5d46e512bcd9fa1d19c294d121dd00a7a"
---

<!-- generated:start -->
# Proof of Integral inequality for Hamilton–Jacobi subsolutions on the torus

The record of the Lean proof of [[Subsolution-Integral-Identity]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.subsolution_integral_identity`, in `PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`
- `PDEBase.HamiltonJacobi.gpv_lemma_3_17_printed_false`, in `PDEBase.HamiltonJacobi.SubsolutionIntegralIdentity`

## Prerequisites

### Used in the statement

- [[Mathlib-Integral]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Measure-Comap]]
- [[Mathlib-Measure-Prod]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Box-Integration-By-Parts]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (42): `Even.pow_nonneg`, `Fin.sum_univ_one`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_neg_distrib`, `Int.cast_mul`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Real.ringHom_apply`, `abs_le`, `add_zero`, `div_pos`, `even_two_mul`, `mul_comm`, `mul_eq_zero`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_nonneg`, `mul_one`, `mul_pos`, `neg_apply`, `neg_le_abs`, `neg_mul`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `one_div`, `one_lt_two`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_pos`, `smul_apply`, `smul_neg`, `smul_smul`, `sq_abs`, `sub_pos`, `sub_self`, `zero_add`, `zero_div`, `zero_le_one`
- Mathlib.Analysis (74): `AddCircle.volume_eq_smul_haarAddCircle`, `ContDiff.add`, `ContDiff.clm_apply`, `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.fderiv_right`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.prodMk`, `Continuous.clm_apply`, `Continuous.norm`, `Continuous.rpow_const`, `ContinuousLinearEquiv.contDiff`, `ContinuousLinearEquiv.hasFDerivAt`, `ContinuousLinearMap.contDiff`, `ContinuousLinearMap.hasFDerivAt`, `DifferentiableAt.comp`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.prodMk`, `EuclideanSpace.inner_single_right`, `EuclideanSpace.norm_sq_eq`, `HasDerivAt.comp`, `HasDerivAt.comp_hasFDerivAt`, `HasDerivAt.congr_simp`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.cos`, `HasFDerivAt.fderiv`, `HasFDerivAt.sin`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.apply_symm_apply`, `LinearIsometryEquiv.norm_map`, `Monotone.deriv_nonneg`, `PiLp.continuousLinearEquiv_symm_apply`, `PiLp.continuous_apply`, `PiLp.ext`, `PiLp.proj_apply`, `PiLp.single_eq_same`, `Real.contDiff_sin`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.cos_sq`, `Real.neg_one_le_sin`, `Real.pi_pos`, `Real.rpow_two`, `Real.sin_add_int_mul_two_pi`, `Real.sin_le_one`, `UnitAddTorus.measurePreserving_equivPiIoc`, `contDiff_const`, `contDiff_id`, `contDiff_pi`, `contDiff_snd`, `contDiff_succ_iff_deriv`, `deriv_const`, `deriv_id'`, `differentiableAt_const`, `differentiableAt_id`, `enorm_ne_top`, `fderiv_comp_add_right`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_integral_of_dominated_loc_of_deriv_le`, `hasDerivAt_pi`, `hasFDerivAt_const`
- Mathlib.Basic (2): `ENNReal.ofReal_one`, `ENNReal.one_ne_top`
- Mathlib.Data (18): `Fin.eq_self_or_eq_succAbove`, `Fin.insertNth_apply_same`, `Fin.insertNth_apply_succAbove`, `Fin.size_positive`, `Fin.succAbove_ne`, `Int.cast_ofNat`, `Int.cast_one`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.rfl`, `Set.ext`, `Set.image_preimage_eq`, `Set.mem_pi`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_univ`, `Set.prod_mono`
- Mathlib.Dynamics (4): `MeasureTheory.MeasurePreserving.comp`, `MeasureTheory.MeasurePreserving.measure_preimage`, `MeasureTheory.MeasurePreserving.restrict_preimage_emb`, `MeasureTheory.MeasurePreserving.symm`
- Mathlib.MeasureTheory (47): `AddCircle.measurePreserving_mk`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.locallyIntegrable`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.surjective`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.preimage`, `MeasurableSet.univ`, `MeasurableSet.univ_pi'`, `MeasureTheory.IntegrableOn.add`, `MeasureTheory.IntegrableOn.mono_set`, `MeasureTheory.IntegrableOn.neg`, `MeasureTheory.Ioc_ae_eq_Icc`, `MeasureTheory.LocallyIntegrable.integrableOn_isCompact`, `MeasureTheory.Measure.ae_eq_set_pi`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_pi_pi`, `MeasureTheory.MeasurePreserving.integrable_comp_emb`, `MeasureTheory.MeasurePreserving.integral_comp`, `MeasureTheory.MeasurePreserving.setIntegral_image_emb`, `MeasureTheory.ae_restrict_mem`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_div`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_zero`, `MeasureTheory.measurePreserving_pi`, `MeasureTheory.measureReal_def`, `MeasureTheory.setIntegral_congr_fun`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.setIntegral_const`, `MeasureTheory.volume_pi`, `MeasureTheory.volume_preserving_piFinSuccAbove`, `PiLp.volume_preserving_ofLp`, `PiLp.volume_preserving_toLp`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`, `intervalIntegral.integral_of_le`, `measurableSet_Icc`, `measurableSet_Ioc`
- Mathlib.Order (19): `Filter.Eventually.of_forall`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne'`, `Pi.le_def`, `Set.Ioc_subset_Icc_self`, `Set.Ioo_subset_Icc_self`, `Set.mem_Ioc`, `Set.pi_univ_Icc`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_min`, `monotone_id`, `ne_of_gt`
- Mathlib.Topology (35): `Continuous.abs`, `Continuous.comp`, `Continuous.comp'`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.finInsertNth`, `Continuous.fun_neg`, `Continuous.fun_pow`, `Continuous.fun_sub`, `Continuous.mul`, `Continuous.pow`, `Continuous.prodMk`, `ContinuousAt.comp`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousWithinAt.continuousAt`, `IsCompact.bddAbove_image`, `IsCompact.image`, `IsCompact.prod`, `IsOpen.mem_nhds`, `IsOpen.prod`, `Metric.ball_mem_nhds`, `Metric.ball_subset_closedBall`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_id'`, `continuous_iff_continuousAt`, `continuous_snd`, `isCompact_univ_pi`, `isOpen_Ioo`, `isOpen_univ`

The proof also uses 567 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
