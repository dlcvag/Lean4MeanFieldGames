---
note: "Lp-Duality-Sigma-Finite"
lean_digest: "sha256:d6982f6826223358d54e26a7b82ad885cb7173de9b3322cbabf8361eb11c2d28"
---

<!-- generated:start -->
# Proof of Duality of Lp on sigma-finite measure spaces

The record of the Lean proof of [[Lp-Duality-Sigma-Finite]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_representer_of_sigmaFinite`, in `AnalysisBase.Lp.DualitySigmaFinite`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Integral]]
- [[Mathlib-Lp]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Mem-Lp]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Lp-Duality-Finite-Measure]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (23): `Finset.sum_insert`, `Pi.add_apply`, `Pi.smul_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `add_mul`, `add_zero`, `div_self`, `le_abs_self`, `map_add`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_one`, `neg_le_abs`, `one_div_pos`, `one_mul`, `smul_eq_mul`, `sub_self`, `tsub_self`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (11): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `ENNReal.continuous_rpow_const`, `ENNReal.zero_rpow_of_pos`, `Real.norm_eq_abs`, `Real.rpow_one`, `enorm_neg`, `enorm_zero`, `norm_nonneg`, `ofReal_norm`
- Mathlib.Basic (6): `DFunLike.ext'`, `ENNReal.HolderConjugate.eq_top_iff_eq_one`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_pos`
- Mathlib.Data (18): `Finset.coe_empty`, `Finset.coe_insert`, `Finset.countable_toSet`, `Finset.induction_on`, `Finset.mem_singleton_self`, `Nat.cast_zero`, `Set.disjoint_iUnion_right`, `Set.empty_union`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_iUnion_eq_or_left`, `Set.iUnion_of_empty`, `Set.inter_eq_left`, `Set.inter_eq_right`, `Set.mem_iUnion₂`, `Set.symmDiff_def`, `Set.univ_inter`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (97): `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.indicator`, `Measurable.pow_const`, `Measurable.prodMk`, `MeasurableSet.biUnion`, `MeasurableSet.iUnion`, `MeasurableSet.inter`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.union`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`, `MeasureTheory.Lp.enorm_def`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Lp.simpleFunc.coe_indicatorConst`, `MeasureTheory.Lp.simpleFunc.denseRange`, `MeasureTheory.Lp.simpleFunc.induction`, `MeasureTheory.Lp.simpleFunc.toLp_eq_toLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Lp.toLp_coeFn`, `MeasureTheory.LpToLpRestrictCLM_coeFn`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_mono_set`, `MeasureTheory.Measure.restrict_restrict_of_subset`, `MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable`, `MeasureTheory.MemLp.aestronglyMeasurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.indicator`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.MemLp.mono_measure`, `MeasureTheory.MemLp.restrict`, `MeasureTheory.MemLp.sub`, `MeasureTheory.SignedMeasure.integrable_rnDeriv`, `MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.StronglyMeasurable.indicator`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.StronglyMeasurable.sub`, `MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk`, `MeasureTheory.ae_all_iff`, `MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.ae_le_of_forall_setIntegral_le`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_ae`, `MeasureTheory.eLpNormEssSup_le_of_ae_bound`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_exponent_top`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eventually_mem_spanningSets`, `MeasureTheory.indicatorConstLp.congr_simp`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.indicatorConstLp_disjoint_union`, `MeasureTheory.indicatorConstLp_empty`, `MeasureTheory.integrable_const`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top`, `MeasureTheory.measurableSet_spanningSets`, `MeasureTheory.measurableSet_spanningSetsIndex`, `MeasureTheory.measureReal_restrict_apply`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_sdiff`, `MeasureTheory.measure_spanningSets_lt_top`, `MeasureTheory.memLp_indicator_iff_restrict`, `MeasureTheory.memLp_one_iff_integrable`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.mem_spanningSetsIndex`, `MeasureTheory.norm_indicatorConstLp`, `MeasureTheory.setIntegral_const`, `MeasureTheory.spanningSets_mono`, `MeasureTheory.tendsto_indicatorConstLp_set`, `MeasureTheory.tendsto_lintegral_of_dominated_convergence`, `MeasureTheory.tendsto_measure_iUnion_atTop`, `MeasureTheory.withDensityᵥ_apply`, `measurable_from_prod_countable_left`, `measurable_id`
- Mathlib.Order (21): `Eq.trans_le`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `Set.sdiff_eq_empty`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_not_gt`, `le_refl`, `le_total`
- Mathlib.Topology (9): `Continuous.continuousAt`, `Continuous.tendsto`, `ContinuousAt.tendsto`, `ContinuousLinearMap.ext`, `DenseRange.equalizer`, `ENNReal.Tendsto.sub`, `HasSum.map`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 369 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
