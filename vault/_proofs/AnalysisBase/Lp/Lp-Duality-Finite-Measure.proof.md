---
note: "Lp-Duality-Finite-Measure"
lean_digest: "sha256:879c55a9ccbbb91907146a5731811c8a5ab152eb2b7c66fc3ef07dfe403fa987"
---

<!-- generated:start -->
# Proof of The dual of $L^p$ on a finite measure space

The record of the Lean proof of [[Lp-Duality-Finite-Measure]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Lp.exists_representer_of_finiteMeasure`, in `AnalysisBase.Lp.Duality`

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

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (36): `Finset.sum_insert`, `Pi.add_apply`, `Pi.smul_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_mul`, `abs_nonneg`, `abs_of_nonneg`, `abs_pos`, `abs_zero`, `add_mul`, `add_zero`, `div_pos`, `div_self`, `exists_nat_ge`, `inv_mul_cancel₀`, `le_abs_self`, `le_of_mul_le_mul_left`, `map_add`, `map_zero`, `mul_comm`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_one_div`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div`, `one_mul`, `pow_one`, `smul_eq_mul`, `sq`, `sq_abs`, `sub_eq_zero_of_eq`, `sub_zero`, `tsub_self`, `zero_lt_one`
- Mathlib.Analysis (21): `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousLinearMap.opNorm_mul_le`, `ENNReal.ofReal_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_mul`, `ENNReal.rpow_one`, `ENNReal.toReal_rpow`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.rpow_add`, `Real.rpow_le_rpow`, `Real.rpow_mul`, `Real.rpow_natCast`, `Real.rpow_nonneg`, `Real.rpow_one`, `Real.rpow_pos_of_pos`, `Real.zero_rpow`, `dist_zero_right`, `norm_mul`, `norm_nonneg`
- Mathlib.Basic (18): `DFunLike.ext'`, `ENNReal.HolderConjugate.lt_top_iff_one_lt`, `ENNReal.HolderConjugate.ne_zero`, `ENNReal.HolderConjugate.toReal_of_ne_top`, `ENNReal.mul_lt_top`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_toReal`, `ENNReal.ofReal_zero`, `ENNReal.toReal_le_of_le_ofReal`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_ofReal`, `Real.HolderConjugate.inv_add_inv_eq_one`, `Real.HolderConjugate.sub_one_mul_conj`, `Real.HolderConjugate.symm`, `Real.HolderTriple.lt`, `Real.HolderTriple.pos`, `eq_or_ne`
- Mathlib.Data (18): `Finset.coe_empty`, `Finset.coe_insert`, `Finset.countable_toSet`, `Finset.induction_on`, `Finset.mem_singleton_self`, `Nat.cast_le`, `Nat.cast_nonneg`, `Nat.cast_one`, `Nat.cast_zero`, `Set.disjoint_iUnion_right`, `Set.empty_union`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_iUnion_eq_or_left`, `Set.iUnion_of_empty`, `Set.mem_iUnion₂`, `Set.symmDiff_def`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (78): `AEMeasurable.ennreal_ofReal`, `ContinuousLinearMap.lpPairing_eq_integral`, `ContinuousLinearMap.norm_holder_apply_apply_le`, `Measurable.abs`, `Measurable.aestronglyMeasurable`, `Measurable.ite`, `Measurable.mul`, `Measurable.pow_const`, `MeasurableSet.biUnion`, `MeasurableSet.iUnion`, `MeasurableSet.nullMeasurableSet`, `MeasurableSet.union`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.AEStronglyMeasurable.congr`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.norm`, `MeasureTheory.L1.integral_eq'`, `MeasureTheory.L1.norm_integral_le`, `MeasureTheory.Lp.aestronglyMeasurable`, `MeasureTheory.Lp.coeFn_add`, `MeasureTheory.Lp.coeFn_smul`, `MeasureTheory.Lp.coeFn_zero`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.memLp`, `MeasureTheory.Lp.norm_def`, `MeasureTheory.Lp.simpleFunc.coe_indicatorConst`, `MeasureTheory.Lp.simpleFunc.denseRange`, `MeasureTheory.Lp.simpleFunc.induction`, `MeasureTheory.Lp.simpleFunc.toLp_eq_toLp`, `MeasureTheory.Lp.stronglyMeasurable`, `MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''`, `MeasureTheory.Lp.toLp_coeFn`, `MeasureTheory.Measure.toENNRealVectorMeasure_apply_measurable`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.of_bound`, `MeasureTheory.MemLp.zero`, `MeasureTheory.SignedMeasure.integrable_rnDeriv`, `MeasureTheory.SignedMeasure.withDensityᵥ_rnDeriv_eq`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.approxOn_mem`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.memLp_approxOn`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.SimpleFunc.tendsto_approxOn_Lp_eLpNorm`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.VectorMeasure.AbsolutelyContinuous.mk`, `MeasureTheory.ae_eq_rfl`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.indicatorConstLp.congr_simp`, `MeasureTheory.indicatorConstLp_coeFn`, `MeasureTheory.indicatorConstLp_disjoint_union`, `MeasureTheory.indicatorConstLp_empty`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_toReal`, `MeasureTheory.lintegral_congr_ae`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_mono`, `MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone`, `MeasureTheory.measure_eq_zero_iff_ae_notMem`, `MeasureTheory.measure_lt_top`, `MeasureTheory.measure_ne_top`, `MeasureTheory.measure_sdiff`, `MeasureTheory.tendsto_indicatorConstLp_set`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.tendsto_measure_iUnion_atTop`, `MeasureTheory.withDensityᵥ_apply`, `measurableSet_eq_fun`, `measurableSet_lt`, `measurable_const`
- Mathlib.Order (25): `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.comp`, `Filter.Tendsto.congr`, `Filter.Tendsto.congr'`, `Filter.eventually_atTop`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_iUnion`, `Set.sdiff_eq_empty`, `eq_or_lt_of_le`, `le_antisymm`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `lt_of_not_ge`, `ne_of_lt`
- Mathlib.Topology (11): `Continuous.tendsto`, `DenseRange.equalizer`, `ENNReal.Tendsto.sub`, `Filter.Tendsto.mul_const`, `HasSum.map`, `Metric.mem_closedBall`, `dist_self`, `le_of_tendsto'`, `subset_closure`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 409 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
