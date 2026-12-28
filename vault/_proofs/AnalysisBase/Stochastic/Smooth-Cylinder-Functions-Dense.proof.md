---
note: "Smooth-Cylinder-Functions-Dense"
lean_digest: "sha256:1c6b2a576dfe3bd2f4f730e1c71df294197d7b472f09d7c9bf7e514d67322d5a"
---

<!-- generated:start -->
# Proof of Smooth functions of finitely many Brownian values are dense in $L^2(\mathcal F_T,P)$

The record of the Lean proof of [[Smooth-Cylinder-Functions-Dense]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.exists_smooth_cylinder_eLpNorm_sub_lt`, in `AnalysisBase.Stochastic.ItoRepresentationDensity`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Mem-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (34): `Finset.mul_sum`, `Finset.sum_congr`, `Pi.smul_apply`, `Pi.sub_apply`, `Right.add_pos_of_nonneg_of_pos`, `Submodule.sub_mem`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_pos_of_pos`, `add_halves`, `conj_trivial`, `exists_nat_ge`, `half_pos`, `inv_pos`, `le_abs_self`, `max_zero_sub_max_neg_zero_eq_self`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `neg_le_abs`, `neg_neg_of_pos`, `one_div`, `one_le_two`, `one_mul`, `smul_eq_mul`, `sq`, `sub_eq_zero`, `sub_mul`, `sub_self`, `sub_zero`, `two_mul`, `zero_lt_one`
- Mathlib.Analysis (34): `Complex.continuous_ofReal`, `Complex.exp_ofReal_mul_I_im`, `Complex.exp_ofReal_mul_I_re`, `Complex.norm_exp_ofReal_mul_I`, `ContDiff.continuous`, `ContDiff.exp`, `ContDiff.mul`, `ContDiff.sum`, `ContDiffBump.contDiff`, `ContDiffBump.continuous`, `ContDiffBump.hasCompactSupport`, `ContDiffBump.le_one`, `ContDiffBump.nonneg`, `ContDiffBump.one_of_mem_closedBall`, `Continuous.cexp`, `ENNReal.continuous_rpow_const`, `ENNReal.rpow_le_rpow`, `ENNReal.zero_rpow_of_pos`, `RCLike.inner_apply`, `Real.exp_add`, `Real.exp_pos`, `Real.norm_eq_abs`, `Submodule.inner_right_of_mem_orthogonal`, `Submodule.starProjection_apply_mem`, `Submodule.sub_starProjection_mem_orthogonal`, `contDiff_apply`, `contDiff_const`, `continuous_enorm`, `dist_eq_norm`, `enorm_le_iff_norm_le`, `enorm_zero`, `mem_closedBall_zero_iff`, `norm_mul`, `ofReal_norm`
- Mathlib.Basic (16): `Complex.ext`, `Complex.im_ofReal_mul`, `Complex.ofReal_sub`, `Complex.re_ofReal_mul`, `Complex.zero_im`, `Complex.zero_re`, `ENNReal.add_lt_add`, `ENNReal.ofReal_add`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_pos`, `ENNReal.toReal_eq_zero_iff`, `ENNReal.toReal_ofReal`, `SetLike.mem_coe`
- Mathlib.Data (7): `Fin.cons_succ`, `Fin.cons_zero`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_univ`
- Mathlib.LinearAlgebra (4): `LinearMap.pi_apply_eq_sum_univ`, `Submodule.mem_span_set'`, `Submodule.span_le`, `Submodule.subset_span`
- Mathlib.Logic (1): `Equiv.symm_apply_apply`
- Mathlib.MeasureTheory (103): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.pow_const`, `Continuous.aestronglyMeasurable`, `Continuous.measurable`, `ContinuousLinearMap.measurable`, `Finset.measurable_sum`, `IsPiSystem.comap`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.cexp`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.complex_ofReal`, `Measurable.const_mul`, `Measurable.ennreal_ofReal`, `Measurable.exp`, `Measurable.fun_comp`, `Measurable.max`, `Measurable.mono`, `Measurable.mul`, `Measurable.mul_const`, `Measurable.neg`, `Measurable.stronglyMeasurable`, `MeasurableSet.compl`, `MeasurableSet.empty`, `MeasurableSet.iUnion`, `MeasurableSet.preimage`, `MeasurableSet.univ`, `MeasurableSpace.comap_generateFrom`, `MeasurableSpace.generateFrom_le`, `MeasurableSpace.induction_on_inter`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.enorm`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.mono`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.neg`, `MeasureTheory.Integrable.ofReal`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.coeFn_fun_finsetSum`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.eq_zero_iff_ae_eq_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Measure.ext_of_charFunDual`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measure_univ_eq_zero`, `MeasureTheory.Measure.restrict_empty`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.MemLp.ae_eq`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_mul`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_mul`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_empty`, `MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite'`, `MeasureTheory.ae_of_all`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.charFunDual_apply`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.generateFrom_measurableCylinders`, `MeasureTheory.integrableOn_zero`, `MeasureTheory.integrable_withDensity_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_eq_lintegral_pos_part_sub_lintegral_neg_part`, `MeasureTheory.integral_iUnion`, `MeasureTheory.integral_map`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.integral_zero_measure`, `MeasureTheory.isClosed_aestronglyMeasurable`, `MeasureTheory.isFiniteMeasure_withDensity_ofReal`, `MeasureTheory.isPiSystem_measurableCylinders`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `MeasureTheory.measureReal_def`, `MeasureTheory.memLp_finsetSum`, `MeasureTheory.memLp_two_iff_integrable_sq`, `MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable`, `MeasureTheory.mem_measurableCylinders`, `MeasureTheory.setIntegral_compl`, `MeasureTheory.setIntegral_congr_set`, `MeasureTheory.stronglyMeasurable_const`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence'`, `MeasureTheory.withDensity_apply`, `Real.measurable_exp`, `integral_im`, `integral_re`, `integral_withDensity_eq_integral_toReal_smul`, `measurable_const`, `measurable_pi_apply`, `measurable_pi_iff`
- Mathlib.Order (22): `Filter.Eventually.exists`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.EventuallyEqSet.compl`, `Filter.EventuallyEqSet.countable_iUnion`, `Filter.EventuallyEqSet.rfl`, `Filter.Tendsto.comp`, `Filter.mp_mem`, `Filter.univ_mem'`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_sup_of_le_left`, `lt_of_not_ge`, `max_le`, `sup_le`
- Mathlib.Probability (17): `MeasureTheory.Filtration.le`, `MeasureTheory.Filtration.mono`, `MeasureTheory.Filtration.natural_eq_comap`, `MeasureTheory.Filtration.stronglyAdapted_natural`, `MeasureTheory.StronglyAdapted.adapted`, `ProbabilityTheory.HasGaussianLaw.map_eq_gaussianReal`, `ProbabilityTheory.IsGaussianProcess.comp_right`, `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_fun_sum`, `ProbabilityTheory.IsGaussianProcess.isProbabilityMeasure`, `ProbabilityTheory.IsGaussianProcess.smul`, `ProbabilityTheory.IsPreBrownianReal.isGaussianProcess`, `ProbabilityTheory.complexMGF.eq_1`, `ProbabilityTheory.eqOn_complexMGF_of_mgf'`, `ProbabilityTheory.mgf.eq_1`, `ProbabilityTheory.mgf_gaussianReal`, `ProbabilityTheory.mgf_pos_iff`, `ProbabilityTheory.mgf_zero'`
- Mathlib.Topology (14): `Continuous.comp'`, `Continuous.mul`, `Continuous.sub`, `Continuous.tendsto`, `Filter.Tendsto.eventually_lt_const`, `HasCompactSupport.mul_right`, `Metric.mem_closure_iff`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Submodule.topologicalClosure_minimal`, `continuous_mul_const`, `interior_univ`, `tendsto_atTop_of_eventually_const`, `tsum_zero`

The proof also uses 449 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
