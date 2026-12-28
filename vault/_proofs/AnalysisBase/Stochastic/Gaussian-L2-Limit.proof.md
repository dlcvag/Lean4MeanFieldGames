---
note: "Gaussian-L2-Limit"
lean_digest: "sha256:55a30b9a4e31dd4f8ac0a3694ea3e152dceb8f72381faee3646ad3eb8a51615a"
---

<!-- generated:start -->
# Proof of An L² limit of normal random vectors is normal

The record of the Lean proof of [[Gaussian-L2-Limit]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Stochastic.hasGaussianLaw_of_tendsto_lintegral_sq`, in `AnalysisBase.Stochastic.GaussianLimit`

## Prerequisites

### Used in the statement

- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Mem-Lp]]

## Theorems used in the proof

- [[Holder-Inequality]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (12): `abs_mul`, `map_sub`, `mul_le_mul'`, `mul_one`, `mul_pow`, `mul_sub`, `one_le_two`, `one_mul`, `sub_sub_cancel`, `two_ne_zero`, `zero_add`, `zero_le`
- Mathlib.Analysis (13): `Complex.continuous_ofReal`, `Complex.exp_add`, `Complex.norm_exp_ofReal_mul_I`, `Continuous.cexp`, `ContinuousLinearMap.le_opENorm`, `ENNReal.continuous_rpow_const`, `ENNReal.rpow_two`, `ENNReal.zero_rpow_of_pos`, `Real.enorm_natCast`, `Real.norm_eq_abs`, `Real.norm_exp_I_mul_ofReal_sub_one_le`, `enorm_ne_top`, `norm_mul`
- Mathlib.Basic (10): `Complex.ofReal_mul`, `Complex.ofReal_sub`, `ENNReal.mul_ne_top`, `ENNReal.ofNat_ne_top`, `ENNReal.ofReal_ne_top`, `ENNReal.pow_le_pow_left`, `ENNReal.pow_ne_top`, `ENNReal.toReal_ofNat`, `ENNReal.zero_lt_top`, `ENNReal.zero_ne_top`
- Mathlib.Data (2): `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.MeasureTheory (29): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.map_map_of_aemeasurable`, `AEMeasurable.sub`, `Continuous.aestronglyMeasurable`, `Continuous.comp_aestronglyMeasurable`, `Continuous.measurable`, `Measurable.aemeasurable`, `Measurable.comp_aemeasurable`, `MeasureTheory.AEStronglyMeasurable.add`, `MeasureTheory.AEStronglyMeasurable.const_mul`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.mul_const`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.ext_of_charFun`, `MeasureTheory.MemLp.eLpNorm_ne_top`, `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.MemLp.sub`, `MeasureTheory.charFun_apply_real`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_le_eLpNorm_of_exponent_le`, `MeasureTheory.eLpNorm_le_mul_eLpNorm_of_ae_le_mul`, `MeasureTheory.integral_map`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_mono`, `MeasureTheory.memLp_iff`, `MeasureTheory.tendsto_integral_of_L1'`
- Mathlib.Order (9): `Eq.le`, `Filter.Eventually.exists`, `Filter.Eventually.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.eventually`, `LE.le.trans`, `LE.le.trans_eq`, `le_refl`
- Mathlib.Probability (7): `ProbabilityTheory.HasGaussianLaw.integrable`, `ProbabilityTheory.HasGaussianLaw.map_eq_gaussianReal`, `ProbabilityTheory.HasGaussianLaw.map_of_measurable`, `ProbabilityTheory.HasGaussianLaw.memLp_two`, `ProbabilityTheory.charFun_gaussianReal`, `ProbabilityTheory.isGaussian_of_isGaussian_map`, `ProbabilityTheory.variance_eq_sub`
- Mathlib.Topology (21): `Continuous.comp'`, `Continuous.const_mul`, `Continuous.div_const`, `Continuous.fst`, `Continuous.fun_sub`, `Continuous.snd`, `Continuous.sup`, `Continuous.tendsto`, `ENNReal.Tendsto.const_mul`, `ENNReal.Tendsto.mul`, `Filter.Tendsto.add`, `Filter.Tendsto.pow`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `continuous_const`, `continuous_id'`, `continuous_mul_const`, `gt_mem_nhds`, `tendsto_const_nhds`, `tendsto_nhds_unique`, `tendsto_of_tendsto_of_tendsto_of_le_of_le`

The proof also uses 316 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
