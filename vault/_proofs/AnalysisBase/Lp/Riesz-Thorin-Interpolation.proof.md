---
note: "Riesz-Thorin-Interpolation"
lean_digest: "sha256:38a8de432bdaf201a62a70dfa2065da1928c9d32a57cf6122c2a8e1384327fbf"
---

<!-- generated:start -->
# Proof of Riesz–Thorin Interpolation Theorem

The record of the Lean proof of [[Riesz-Thorin-Interpolation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.riesz_thorin_interpolation`, in `AnalysisBase.Lp.RieszThorin`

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
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (74): `Finset.mul_sum`, `Finset.sum_add_distrib`, `Finset.sum_congr`, `Finset.sum_eq_single`, `Finset.sum_eq_zero`, `Finset.sum_insert`, `Finset.sum_le_sum`, `Finset.sum_sub_distrib`, `Pi.add_apply`, `Pi.smul_apply`, `Pi.zero_apply`, `Real.ringHom_apply`, `RingHom.id_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `Set.piecewise_eq_indicator`, `abs_mul`, `abs_ne_zero`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos`, `abs_zero`, `add_le_add`, `add_mul`, `add_zero`, `div_le_one_of_le₀`, `div_one`, `div_pos`, `div_self`, `div_zero`, `eq_div_iff`, `exists_nat_ge`, `inv_mul_cancel₀`, `inv_pos`, `inv_zero`, `le_abs_self`, `le_of_mul_le_mul_left`, `map_add`, `map_zero`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_one_div_cancel`, `mul_pos`, `neg_eq_zero`, `neg_mul`, `neg_neg`, `neg_neg_of_pos`, `one_div`, `one_div_le_one_div_of_le`, `one_mul`, `one_ne_zero`, `pow_one`, `sq`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_neg_eq_add`, `sub_nonneg`, `sub_self`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_lt_one`
- Mathlib.Analysis (64): `Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`, `Complex.abs_re_le_norm`, `Complex.continuous_ofReal`, `Complex.cos_arg`, `Complex.cpow_one`, `Complex.normSq_eq_norm_sq`, `Complex.norm_I`, `Complex.norm_cpow_eq_rpow_re_of_pos`, `Complex.norm_def`, `Complex.norm_mul`, `Complex.norm_real`, `Complex.sin_arg`, `Continuous.norm`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `Differentiable.add_const`, `Differentiable.const_cpow`, `Differentiable.const_mul`, `Differentiable.diffContOnCl`, `Differentiable.fun_sum`, `Differentiable.mul`, `Differentiable.mul_const`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.one_rpow`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_lt_top_of_nonneg`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.toReal_rpow`, `LinearMap.extendOfNorm_eq`, `LinearMap.opNorm_extendOfNorm_le`, `Real.continuous_cos`, `Real.continuous_sin`, `Real.cos_add_two_pi`, `Real.cos_sq_add_sin_sq`, `Real.cos_sub`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.pi_pos`, `Real.rpow_add`, `Real.rpow_le_one`, `Real.rpow_le_rpow`, `Real.rpow_le_rpow_of_exponent_le`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.rpow_zero`, `Real.sin_pi_div_two`, `Real.sin_zero`, `Real.sqrt_one`, `Real.zero_rpow`, `differentiable_id`, `integral_cos`, `norm_add_le`, `norm_eq_zero`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_pos_iff`, `norm_smul`, `norm_sum_le`, `norm_zero`
- Mathlib.Basic (43): `Complex.eta`, `Complex.ext`, `Complex.mul_im`, `Complex.mul_re`, `Complex.normSq_apply`, `Complex.ofReal_add`, `Complex.ofReal_div`, `Complex.ofReal_mul`, `Complex.ofReal_ne_zero`, `Complex.ofReal_neg`, `Complex.ofReal_one`, `Complex.ofReal_re`, `Complex.ofReal_sub`, `Complex.ofReal_sum`, `DFunLike.ext'`, `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.ne_zero`, `ENNReal.HolderConjugate.toReal_of_ne_top`, `ENNReal.le_ofReal_iff_toReal_le`, `ENNReal.mul_le_mul_iff_right`, `ENNReal.mul_lt_top`, `ENNReal.mul_ne_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_ofReal_iff`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ne_top`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_mono`, `ENNReal.toReal_mul`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `ENNReal.toReal_pos`, `Real.HolderConjugate.inv_add_inv_eq_one`, `Real.HolderConjugate.sub_one_mul_conj`, `Real.HolderConjugate.symm`, `Real.HolderTriple.lt`, `Real.HolderTriple.pos`, `eq_or_ne`
- Mathlib.Data (10): `Finset.induction_on`, `Finset.mem_erase`, `Finset.ne_of_mem_erase`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.eq_univ_of_forall`, `Set.mem_preimage`, `Set.mem_singleton_iff`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (97): `AEMeasurable.ennreal_ofReal`, `Continuous.integrableOn_Ioc`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.lpPairing_eq_integral`, `Function.Periodic.intervalIntegral_add_eq`, `Measurable.abs`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.ennreal_ofReal`, `Measurable.ite`, `Measurable.mul`, `Measurable.pow_const`, `Measurable.prodMk`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.abs`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.L1.integrable_coeFn`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eLpNorm_ne_top`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_le_of_ae_bound`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Lp.simpleFunc.dense`, `MeasureTheory.Lp.simpleFunc.toSimpleFunc_eq_toFun`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.eLpNorm_lt_top`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.coe_add`, `MeasureTheory.SimpleFunc.coe_smul`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.ext`, `MeasureTheory.SimpleFunc.measurable`, `MeasureTheory.SimpleFunc.measurableSet_preimage`, `MeasureTheory.SimpleFunc.memLp_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.mem_range_self`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_le_eLpNormEssSup`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ`, `MeasureTheory.eLpNorm_one_eq_lintegral_enorm`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mono_ae`, `MeasureTheory.integral_nonneg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_toReal`, `MeasureTheory.integral_zero`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_const_mul'`, `MeasureTheory.lintegral_lintegral_swap`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_ne_top`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `intervalIntegral.integral_add_adjacent_intervals`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`, `intervalIntegral.integral_of_le`, `intervalIntegral.integral_zero`, `measurableSet_eq_fun`, `measurableSet_lt`, `measurable_const`, `measurable_fst`, `measurable_snd`
- Mathlib.Order (31): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.congr'`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans'`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Ne.lt_top`, `Set.mem_Icc`, `eq_or_lt_of_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_top`, `lt_max_of_lt_left`, `lt_of_le_of_ne`, `lt_of_not_ge`, `lt_top_iff_ne_top`, `lt_trichotomy`, `ne_of_gt`, `ne_of_lt`, `not_lt`
- Mathlib.Topology (18): `Continuous.abs`, `Continuous.comp'`, `Continuous.const_mul`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.snd`, `DenseRange.equalizer`, `DenseRange.induction_on`, `Rat.denseRange_cast`, `closure_mono`, `continuous_add`, `continuous_const`, `continuous_id'`, `continuous_mul_const`, `denseRange_iff_closure_range`, `isClosed_le`, `le_of_tendsto'`, `tendsto_const_nhds`

The proof also uses 557 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
