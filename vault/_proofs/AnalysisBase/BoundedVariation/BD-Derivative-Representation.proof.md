---
note: "BD-Derivative-Representation"
lean_digest: "sha256:8003b6301a39aa71d7d8c28595e1fa5b96f60dca46b7a58c20386dc40a77efdc"
---

<!-- generated:start -->
# Proof of Representation of the symmetric gradient by measures

The record of the Lean proof of [[BD-Derivative-Representation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.memBD_iff_exists_hasBDDerivative`, in `AnalysisBase.BoundedVariation.DeformationStructure`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Bounded-Variation]]
- [[BD-Derivative]]
- [[Mathlib-E-Lp-Norm]]
- [[Bounded-Deformation]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

None from the book.

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (55): `AddHom.mk.congr_simp`, `Finset.mul_sum`, `Finset.single_le_sum`, `Finset.sum_add_distrib`, `Finset.sum_comm`, `Finset.sum_congr`, `Finset.sum_const_zero`, `Finset.sum_div`, `Finset.sum_ite_eq'`, `Finset.sum_ite_irrel`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `LinearEquiv.ofInjective_symm_apply`, `LinearEquiv.symm_apply_apply`, `LinearMap.mk.congr_simp`, `Real.ringHom_apply`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_le`, `abs_neg`, `abs_nonneg`, `add_apply`, `add_comm`, `add_div`, `add_le_add`, `add_le_add_left`, `add_nonneg`, `add_self_div_two`, `add_smul`, `add_zero`, `div_one`, `map_add`, `map_zero`, `mul_comm`, `mul_le_mul`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_pos_of_neg_of_neg`, `mul_pow`, `neg_eq_zero`, `neg_le_abs`, `neg_le_iff_add_nonneg`, `neg_mul`, `neg_neg`, `one_mul`, `one_pos`, `smul_apply`, `sq_abs`, `sq_nonneg`, `sub_eq_zero_of_eq`, `zero_add`
- Mathlib.Analysis (29): `ContDiff.add`, `ContDiff.const_smul`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.neg`, `Continuous.bounded_above_of_compact_support`, `Continuous.clm_apply`, `ContinuousLinearMap.le_opNorm`, `ContinuousLinearMap.opNorm_lsmul_le`, `HasCompactSupport.fderiv_apply`, `LinearMap.bound_of_ball_bound'`, `LinearMap.mkContinuous_norm_le`, `Real.norm_eq_abs`, `abs_norm`, `contDiff_const`, `contDiff_infty`, `dist_zero_right`, `exists_extension_norm_eq`, `fderiv_const_mul`, `fderiv_fun_add`, `norm_add_le`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_zero`, `ofReal_norm`, `riesz_extension`
- Mathlib.Basic (11): `ENNReal.ofReal_le_iff_le_toReal`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_of_le_toReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_toReal`, `ENNReal.sum_lt_top`, `ENNReal.sum_ne_top`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_sum`, `ite_and`
- Mathlib.Data (6): `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.mem_univ`, `Set.subset_univ`, `Set.union_subset`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.MeasureTheory (56): `BoundedContinuousFunction.integrable`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.integrable_comp`, `IsOpen.measurableSet`, `IsOpen.measure_eq_iSup_isCompact`, `MeasurableSet.compl`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.add`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_smul`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.div_const`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.variation_withDensityᵥ`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.induction`, `MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.norm_approxOn_zero_le`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_map`, `MeasureTheory.VectorMeasure.norm_integral_le_of_norm_le_const`, `MeasureTheory.VectorMeasure.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.VectorMeasure.tendsto_integral_of_dominated_convergence`, `MeasureTheory.VectorMeasure.variation.congr_simp`, `MeasureTheory.VectorMeasure.variation_map_le`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.ae_of_all`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_finsetSum`, `MeasureTheory.integral_add`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_const_mul`, `MeasureTheory.integral_div`, `MeasureTheory.integral_finsetSum`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_smul`, `MeasureTheory.isFiniteMeasure_of_le`, `MeasureTheory.measure_empty`, `MeasureTheory.measure_mono`, `MeasureTheory.tendsto_integral_of_dominated_convergence`, `MeasureTheory.withDensity_mono`, `MeasureTheory.withDensity_one`, `MeasureTheory.withDensityᵥ_apply`, `RealRMK.integral_rieszMeasure`, `RealRMK.rieszMeasure_le_of_eq_one`, `measurable_fst`
- Mathlib.Order (12): `Filter.Eventually.of_forall`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.ne`, `Set.compl_inter_self`, `iSup_le`, `le_antisymm`, `le_iSup`, `le_of_not_gt`, `le_rfl`, `le_total`
- Mathlib.Topology (40): `BoundedContinuousFunction.const_apply`, `BoundedContinuousFunction.continuous`, `BoundedContinuousFunction.ext`, `BoundedContinuousFunction.neg_norm_le_apply`, `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `BoundedContinuousFunction.ofNormedAddCommGroup.congr_simp`, `CompactlySupportedContinuousMap.mk.congr_simp`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.fst`, `Continuous.prodMk`, `Continuous.snd`, `Filter.Tendsto.smul_const`, `HasCompactSupport.add`, `HasCompactSupport.intro`, `HasCompactSupport.mul_right`, `HasCompactSupport.neg`, `HasCompactSupport.smul_left`, `HasCompactSupport.zero`, `IsClosed.closure_eq`, `IsCompact.prod`, `Metric.mem_closedBall`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_mul`, `continuous_snd`, `continuous_subtype_val`, `exists_continuousMap_one_of_isCompact_subset_isOpen`, `image_eq_zero_of_notMem_tsupport`, `isCompact_univ`, `isOpen_univ`, `tendsto_nhds_unique`, `tsupport_add`, `tsupport_fun_neg`, `tsupport_mul_subset_left`, `tsupport_smul_subset_right`, `tsupport_zero`

The proof also uses 562 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
