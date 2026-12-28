---
note: "Gaussian-Linear-Estimate"
lean_digest: "sha256:a9b7ef18590b625d4b0f13412843961f062aa949d0afc618f5fc1fc929b4c0f4"
---

<!-- generated:start -->
# Proof of For Gaussian observations the best linear estimate is the best estimate

The record of the Lean proof of [[Gaussian-Linear-Estimate]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.starProjection_closure_span_ae_eq_condExp`, in `AnalysisBase.Stochastic.GaussianLinearEstimate`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

## Theorems used in the proof

- [[Conditional-Expectation-Projection]]
- [[Holder-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (35): `Fin.sum_univ_add`, `Finset.mul_sum`, `Finset.sum_congr`, `Finset.sum_const`, `OfNat.ofNat_ne_zero`, `Pi.add_apply`, `Pi.mul_apply`, `Pi.smul_apply`, `Pi.sub_apply`, `abs_mul`, `add_zero`, `le_add_self`, `map_sub`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul'`, `mul_one`, `mul_pow`, `mul_sub`, `one_le_two`, `one_mul`, `one_smul`, `smul_apply`, `smul_eq_mul`, `sub_apply`, `sub_self`, `sub_sub_cancel`, `sub_sub_sub_cancel_left`, `sub_zero`, `sum_apply`, `two_ne_zero`, `zero_add`, `zero_le`, `zero_pow`
- Mathlib.Analysis (19): `Complex.continuous_ofReal`, `Complex.exp_add`, `Complex.norm_exp_ofReal_mul_I`, `Continuous.cexp`, `ContinuousLinearMap.le_opENorm`, `ENNReal.continuous_rpow_const`, `ENNReal.rpow_two`, `ENNReal.zero_rpow_of_pos`, `Real.enorm_natCast`, `Real.inner_apply`, `Real.norm_eq_abs`, `Real.norm_exp_I_mul_ofReal_sub_one_le`, `Submodule.inner_right_of_mem_orthogonal`, `Submodule.starProjection_apply_mem`, `Submodule.sub_starProjection_mem_orthogonal`, `enorm_ne_top`, `enorm_sub_rev`, `nnnorm_zero`, `norm_mul`
- Mathlib.Basic (11): `Complex.ofReal_mul`, `Complex.ofReal_sub`, `ENNReal.mul_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_ne_top`, `ENNReal.pow_le_pow_left`, `ENNReal.pow_ne_top`, `ENNReal.toReal_ofNat`, `ENNReal.zero_lt_top`, `ENNReal.zero_ne_top`, `SetLike.mem_coe`
- Mathlib.Data (11): `Fin.append_left`, `Fin.append_right`, `Fin.cons_succ`, `Finset.card_singleton`, `Finset.univ_eq_empty`, `Finset.univ_unique`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.mem_insert`, `Set.mem_insert_of_mem`
- Mathlib.LinearAlgebra (3): `Submodule.span_induction`, `Submodule.span_le`, `Submodule.subset_span`
- Mathlib.MeasureTheory (69): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.map_map_of_aemeasurable`, `AEMeasurable.prodMk`, `AEMeasurable.sub`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.measurable`, `Measurable.add_const`, `Measurable.aemeasurable`, `Measurable.comap_le`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.mono`, `Measurable.stronglyMeasurable`, `MeasurableSpace.comap_comp`, `MeasurableSpace.comap_mono`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.mul_const`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.L2.inner_def`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_sub`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm'`, `MeasureTheory.Measure.ext_of_charFun`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.integrable`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.sub`, `MeasureTheory.StronglyMeasurable.aestronglyMeasurable`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_of_all`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.charFun_apply_real`, `MeasureTheory.condExp_add`, `MeasureTheory.condExp_congr_ae`, `MeasureTheory.condExp_of_aestronglyMeasurable'`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`, `MeasureTheory.eLpNorm_nnreal_pow_eq_lintegral`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_map`, `MeasureTheory.isClosed_aestronglyMeasurable`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.memLp_const`, `MeasureTheory.memLp_iff`, `MeasureTheory.mem_lpMeas_iff_aestronglyMeasurable`, `MeasureTheory.tendsto_integral_of_L1'`, `comap_measurable`, `measurable_id`, `measurable_id'`, `measurable_pi_apply`, `measurable_pi_iff`
- Mathlib.Order (19): `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.add`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `iSup₂_le`, `le_iSup_of_le`, `le_iSup₂`, `le_refl`, `le_rfl`, `sup_of_le_left`
- Mathlib.Probability (17): `MeasureTheory.condExp_indep_eq`, `ProbabilityTheory.HasGaussianLaw.congr`, `ProbabilityTheory.HasGaussianLaw.indepFun_of_covariance_eval`, `ProbabilityTheory.HasGaussianLaw.integrable`, `ProbabilityTheory.HasGaussianLaw.map`, `ProbabilityTheory.HasGaussianLaw.map_eq_gaussianReal`, `ProbabilityTheory.HasGaussianLaw.map_of_measurable`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.Indep.symm`, `ProbabilityTheory.IndepFun.comp`, `ProbabilityTheory.IndepFun_iff_Indep`, `ProbabilityTheory.charFun_gaussianReal`, `ProbabilityTheory.covariance_eq_sub`, `ProbabilityTheory.indep_iSup_of_directed_le`, `ProbabilityTheory.indep_of_indep_of_le_left`, `ProbabilityTheory.isGaussian_of_isGaussian_map`, `ProbabilityTheory.variance_eq_sub`
- Mathlib.Topology (27): `Continuous.comp'`, `Continuous.const_mul`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_sub`, `Continuous.snd`, `Continuous.sup`, `Continuous.tendsto`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.mul`, `ENNReal.continuous_pow`, `Filter.Tendsto.add`, `Filter.Tendsto.pow`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `IsSeqClosed.isClosed`, `Submodule.le_topologicalClosure`, `Submodule.topologicalClosure_coe`, `Submodule.topologicalClosure_minimal`, `closure_minimal`, `continuous_const`, `continuous_id'`, `continuous_mul_const`, `gt_mem_nhds`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 461 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
