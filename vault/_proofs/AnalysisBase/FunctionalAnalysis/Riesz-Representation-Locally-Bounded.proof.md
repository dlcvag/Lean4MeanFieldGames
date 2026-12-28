---
note: "Riesz-Representation-Locally-Bounded"
lean_digest: "sha256:971cf816ffa910825865a5fa6af8857829b5b3516ed2c95f64bc614ad32b299e"
---

<!-- generated:start -->
# Proof of Riesz representation of locally bounded vector functionals by a Radon measure and a unit density

The record of the Lean proof of [[Riesz-Representation-Locally-Bounded]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.FunctionalAnalysis.riesz_representation_radon`, in `AnalysisBase.FunctionalAnalysis.LocalVectorRiesz`
- `AnalysisBase.FunctionalAnalysis.riesz_representation_radon_locallyCompact`, in `AnalysisBase.FunctionalAnalysis.LocalVectorRiesz`
- `AnalysisBase.FunctionalAnalysis.riesz_representation_unique`, in `AnalysisBase.FunctionalAnalysis.LocalVectorRiesz`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Lp]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Lp-Duality-Sigma-Finite]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (86): `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_ite_eq`, `Finset.sum_le_sum`, `Function.mem_support`, `LinearMap.exists_rightInverse_of_surjective`, `LinearMap.mem_range_self`, `LinearMap.range_rangeRestrict`, `Pi.single_apply`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_add_le`, `abs_inv`, `abs_le`, `abs_mul`, `abs_nonneg`, `abs_nonpos_iff`, `abs_of_nonneg`, `abs_of_nonpos`, `abs_of_pos`, `abs_pos`, `abs_sub_comm`, `abs_zero`, `add_div`, `add_le_add`, `add_le_add_right`, `add_smul`, `add_sub_cancel`, `add_zero`, `conj_trivial`, `div_le_iff₀`, `div_le_one`, `div_mul_cancel₀`, `div_mul_eq_mul_div`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `inv_le_one_of_one_le₀`, `inv_mul_cancel₀`, `inv_mul_le_iff₀`, `inv_one`, `inv_zero`, `le_abs_self`, `le_inv_mul_iff₀`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_sub`, `map_sum`, `map_zero`, `mul_assoc`, `mul_comm`, `mul_inv_cancel₀`, `mul_ite`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_nonneg`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pos_iff_ne_zero`, `pow_le_pow_iff_left₀`, `pow_le_pow_left₀`, `smul_eq_mul`, `smul_sub`, `smul_zero`, `sq_nonneg`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_nonneg`, `sub_self`, `two_ne_zero`, `zero_le_one`, `zero_pow`, `zero_smul`
- Mathlib.Analysis (40): `Continuous.bounded_above_of_compact_support`, `Continuous.nnnorm`, `Continuous.norm`, `EuclideanSpace.inner_single_right`, `Filter.Tendsto.norm`, `LinearMap.mkContinuous_norm_le`, `PiLp.ext`, `PiLp.norm_single`, `Real.norm_eq_abs`, `WithLp.ofLp_sum`, `continuous_norm`, `enorm_ne_top`, `exists_extension_norm_eq`, `inner_self_eq_norm_sq_to_K`, `inner_smul_left`, `inner_smul_right`, `inner_sub_left`, `inner_sub_right`, `inner_sum`, `inner_zero_left`, `nnnorm_zero`, `norm_add_le`, `norm_inner_le_norm`, `norm_inv`, `norm_le_insert'`, `norm_ne_zero_iff`, `norm_neg`, `norm_nonneg`, `norm_norm`, `norm_pos_iff`, `norm_smul`, `norm_sub_le`, `norm_sub_rev`, `norm_sub_sq_real`, `norm_sum_le`, `norm_zero`, `ofReal_norm`, `real_inner_le_norm`, `real_inner_self_eq_norm_sq`, `squeeze_zero_norm`
- Mathlib.Basic (17): `DFunLike.ext`, `ENNReal.lt_iff_exists_real_btwn`, `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.one_ne_top`, `ENNReal.toReal_nonneg`, `NNReal.coe_mul`, `NNReal.coe_nonneg`, `NNReal.eq`, `Real.coe_toNNReal`, `Real.toNNReal_add`, `Real.toNNReal_zero`, `eq_or_ne`
- Mathlib.Data (4): `Fintype.card_fin`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (69): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Finset.aestronglyMeasurable_fun_sum`, `IsCompact.measurableSet`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `MeasureTheory.AEStronglyMeasurable.const_smul`, `MeasureTheory.AEStronglyMeasurable.indicator`, `MeasureTheory.AEStronglyMeasurable.inner`, `MeasureTheory.AEStronglyMeasurable.inv₀`, `MeasureTheory.AEStronglyMeasurable.norm`, `MeasureTheory.AEStronglyMeasurable.pow`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.AEStronglyMeasurable.sub`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.exists_hasCompactSupport_integral_sub_le`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.pos_part`, `MeasureTheory.Integrable.sub`, `MeasureTheory.IntegrableOn.sub`, `MeasureTheory.L1.norm_eq_integral_norm`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Measure.ext`, `MeasureTheory.Measure.integrableOn_of_bounded`, `MeasureTheory.MemLp.add`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.const_smul`, `MeasureTheory.MemLp.toLp_add`, `MeasureTheory.MemLp.toLp_congr`, `MeasureTheory.MemLp.toLp_const_smul`, `MeasureTheory.abs_integral_le_integral_abs`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.aestronglyMeasurable_const`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.integrableOn_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integrable_indicator_iff`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_indicator_const`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.lintegral_indicator_one`, `MeasureTheory.lintegral_mono`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.norm_integral_le_of_norm_le`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.setIntegral_const`, `NNRealRMK.integral_rieszMeasure`, `Set.measure_eq_iInf_isOpen`
- Mathlib.Order (36): `Eq.le`, `Eq.trans_le`, `Filter.Eventually.of_forall`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.eq_or_lt`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `csSup_le`, `eq_or_lt_of_le`, `iInf_congr`, `iSup_congr`, `iSup_le`, `le_antisymm`, `le_csSup`, `le_iSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_eq`, `le_of_forall_lt`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_top`, `le_total`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `ne_of_gt`
- Mathlib.Topology (27): `CompactlySupportedContinuousMap.coe_sum`, `CompactlySupportedContinuousMap.hasCompactSupport`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.inv₀`, `Continuous.max`, `Continuous.smul`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousAt.div`, `ContinuousAt.eventually_ne`, `ContinuousAt.smul`, `ContinuousMap.continuous`, `HasCompactSupport.comp_left`, `HasCompactSupport.intro`, `HasCompactSupport.isCompact`, `NNReal.continuous_coe`, `closure_mono`, `continuous_const`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_real_toNNReal`, `exists_continuousMap_one_of_isCompact_subset_isOpen`, `image_eq_zero_of_notMem_tsupport`, `subset_tsupport`, `tsupport_neg`, `tsupport_smul_subset_left`

The proof also uses 572 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
