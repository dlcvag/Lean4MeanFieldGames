---
note: "Box-Rellich-Totally-Bounded"
lean_digest: "sha256:056ea25f4cb5065ef635f076c3ea9cdecfbc84f213f40c61962e9056de292c08"
---

<!-- generated:start -->
# Proof of Rellich total boundedness for $C^1$ functions on a box

The record of the Lean proof of [[Box-Rellich-Totally-Bounded]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.Sobolev.box_c1_rellich_totallyBounded`, in `AnalysisBase.Sobolev.BoxRellich`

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

- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Measure-Prod]]
- [[Notation]]
- [[Uniform-Lp-Tails]]

## Theorems used in the proof

- [[Minkowski-Integral-Inequality]]
- [[Kolmogorov-Riesz]]
- [[Ascoli-Arzela]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (67): `Finset.mul_sum`, `Finset.prod_eq_one`, `Finset.prod_eq_zero`, `Finset.prod_le_one₀`, `Finset.prod_nonneg`, `Finset.single_le_sum`, `Finset.sum_apply`, `Finset.sum_congr`, `Finset.sum_insert`, `Finset.sum_ite_eq`, `Finset.sum_le_sum`, `Finset.sum_nonneg`, `Pi.single_apply`, `Pi.single_eq_of_ne`, `Pi.single_eq_same`, `Right.add_pos_of_nonneg_of_pos`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `abs_mul`, `abs_nonneg`, `abs_of_neg`, `abs_of_nonneg`, `add_le_add`, `add_zero`, `div_le_self`, `div_mul_cancel₀`, `div_nonpos_of_nonpos_of_nonneg`, `div_pos`, `le_add_self`, `le_self_add`, `map_sum`, `mul_add`, `mul_assoc`, `mul_comm`, `mul_ite`, `mul_le_mul`, `mul_le_mul'`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `neg_eq_zero`, `neg_neg_of_pos`, `one_div_nonneg`, `one_le_div`, `one_le_pow₀`, `one_mul`, `one_ne_zero`, `one_smul`, `pow_pos`, `pow_succ'`, `pow_zero`, `smul_eq_mul`, `sub_eq_zero_of_eq`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_zero`, `two_mul`, `zero_add`, `zero_apply`, `zero_le`, `zero_le_one`, `zero_lt_one`, `zero_smul`
- Mathlib.Analysis (61): `ContDiff.comp`, `ContDiff.contDiffAt`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.div_const`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.sub`, `ContDiffAt.continuousAt_fderiv`, `Continuous.clm_apply`, `ContinuousLinearMap.opNorm_le_bound`, `ContinuousOn.enorm`, `ContinuousWithinAt.enorm`, `Convex.closure_interior_eq_closure_of_nonempty_interior`, `Convex.lipschitzOnWith_of_nnnorm_fderiv_le`, `DifferentiableAt.hasFDerivAt`, `ENNReal.mul_rpow_of_nonneg`, `ENNReal.rpow_le_rpow`, `ENNReal.rpow_le_rpow_of_exponent_le`, `ENNReal.rpow_one`, `Filter.EventuallyEq.fderiv_eq`, `HasDerivAt.comp`, `HasDerivAt.congr_deriv`, `HasDerivAt.congr_of_eventuallyEq`, `HasDerivAt.congr_simp`, `HasDerivAt.const_add`, `HasDerivAt.mul`, `HasDerivAt.smul_const`, `HasDerivAt.sub`, `HasFDerivAt.comp_hasDerivAt`, `IsCompact.exists_bound_of_continuousOn`, `PiLp.continuous_toLp`, `PiLp.norm_apply_le`, `Real.enorm_eq_ofReal`, `Real.enorm_eq_ofReal_abs`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `Real.smoothTransition.contDiff`, `Real.smoothTransition.le_one`, `Real.smoothTransition.nonneg`, `Real.smoothTransition.one_of_one_le`, `Real.smoothTransition.zero_of_nonpos`, `contDiff_apply`, `contDiff_const`, `contDiff_id`, `contDiff_prod`, `continuous_norm`, `convex_Icc`, `dist_zero_right`, `fderiv_const_apply`, `hasDerivAt_const`, `hasDerivAt_id`, `hasDerivAt_id'`, `norm_le_pi_norm`, `norm_mul`, `norm_nonneg`, `norm_smul`, `norm_sum_le`, `norm_zero`, `ofReal_norm`
- Mathlib.Basic (20): `ENNReal.ofReal_add`, `ENNReal.ofReal_eq_zero`, `ENNReal.ofReal_le_ofReal`, `ENNReal.ofReal_le_one`, `ENNReal.ofReal_lt_ofReal_iff`, `ENNReal.ofReal_mul`, `ENNReal.ofReal_ofNat`, `ENNReal.ofReal_one`, `ENNReal.ofReal_pos`, `ENNReal.ofReal_pow`, `ENNReal.ofReal_sum_of_nonneg`, `ENNReal.pow_lt_top`, `ENNReal.toReal_mono`, `ENNReal.toReal_ofNat`, `ENNReal.toReal_pow`, `NNReal.coe_le_coe`, `Set.Finite.to_subtype`, `Set.toFinite`, `eq_or_ne`, `not_and_or`
- Mathlib.Data (22): `Fin.cons_succ`, `Fin.cons_zero`, `Fin.insertNthEquiv_zero`, `Finset.induction_on`, `Finset.mem_univ`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Finite.countable`, `Set.Finite.insert`, `Set.ext`, `Set.finite_range`, `Set.finite_singleton`, `Set.finite_univ`, `Set.inter_eq_left`, `Set.inter_subset_left`, `Set.mem_iUnion₂`, `Set.mem_insert_iff`, `Set.mem_preimage`, `Set.mem_prod`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.univ_inter`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.symm`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (3): `Module.Basis.sum_repr`, `Pi.basisFun_apply`, `Pi.basisFun_repr`
- Mathlib.Logic (2): `Function.update_of_ne`, `Function.update_self`
- Mathlib.MeasureTheory (83): `BoundedContinuousFunction.coeFn_toLp`, `Continuous.aestronglyMeasurable`, `Continuous.intervalIntegrable`, `Continuous.measurable`, `Homeomorph.measurableEmbedding`, `IntervalIntegrable.add`, `IntervalIntegrable.continuousOn_mul`, `IsCompact.measure_lt_top`, `IsOpen.measurableSet`, `IsOpen.measure_eq_zero_iff`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.enorm`, `Measurable.ite`, `Measurable.lintegral_prod_right'`, `Measurable.mul`, `Measurable.pow_const`, `MeasurableEmbedding.eLpNorm_map_measure`, `MeasurableEquiv.measurable`, `MeasurableEquiv.measurableEmbedding`, `MeasurableEquiv.piFinSuccAbove_symm_apply`, `MeasurableSet.compl`, `MeasurableSet.nullMeasurableSet`, `MeasureTheory.Ico_ae_eq_Icc`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Ioc_ae_eq_Icc`, `MeasureTheory.Lp.edist_toLp_toLp`, `MeasureTheory.Lp.ext`, `MeasureTheory.Lp.norm_toLp`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_apply_univ`, `MeasureTheory.Measure.restrict_congr_set`, `MeasureTheory.Measure.restrict_eq_zero`, `MeasureTheory.Measure.restrict_le_self`, `MeasureTheory.MeasurePreserving.setLIntegral_comp_preimage_emb`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.ae.congr_simp`, `MeasureTheory.ae_iff`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.ae_restrict_of_forall_mem`, `MeasureTheory.ae_zero`, `MeasureTheory.eLpNormEssSup_le_eLpNorm_top`, `MeasureTheory.eLpNorm_add_le`, `MeasureTheory.eLpNorm_congr_ae`, `MeasureTheory.eLpNorm_const_smul`, `MeasureTheory.eLpNorm_eq_lintegral_rpow_enorm_toReal`, `MeasureTheory.eLpNorm_fun_zero`, `MeasureTheory.eLpNorm_indicator_eq_eLpNorm_restrict`, `MeasureTheory.eLpNorm_mono`, `MeasureTheory.eLpNorm_mono_measure`, `MeasureTheory.eLpNorm_zero`, `MeasureTheory.enorm_ae_le_eLpNormEssSup`, `MeasureTheory.enorm_integral_le_lintegral_enorm`, `MeasureTheory.integral_eq_of_hasDerivAt_off_countable`, `MeasureTheory.lintegral_add_right_eq_self`, `MeasureTheory.lintegral_const`, `MeasureTheory.lintegral_const_mul`, `MeasureTheory.lintegral_mono_fn'`, `MeasureTheory.lintegral_prod`, `MeasureTheory.lintegral_union`, `MeasureTheory.measurePreserving_add_right`, `MeasureTheory.measurePreserving_piFinSuccAbove`, `MeasureTheory.measure_mono_null`, `MeasureTheory.setLIntegral_congr_fun`, `PiLp.volume_preserving_ofLp`, `Real.volume_Icc_pi`, `Real.volume_uIoc`, `intervalIntegrable_iff`, `intervalIntegral.norm_intervalIntegral_eq`, `measurableSet_Icc`, `measurableSet_Ico`, `measurableSet_Ioc`, `measurableSet_closedBall`, `measurableSet_lt`, `measurableSet_uIoc`, `measurable_const`, `measurable_id`, `measurable_pi_apply`, `measure_Ioc_lt_top`
- Mathlib.Order (34): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Pi.le_def`, `Set.Icc_union_Ioc_eq_Icc`, `Set.Ico_union_Icc_eq_Icc`, `Set.Ioo_subset_Icc_self`, `Set.mem_Icc`, `disjoint_iff_inf_le`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_trans`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_right`, `min_eq_left`, `min_eq_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (71): `Bornology.IsBounded.subset_closedBall`, `BoundedContinuousFunction.norm_coe_le_norm`, `BoundedContinuousFunction.norm_le`, `Continuous.abs`, `Continuous.add_const`, `Continuous.comp`, `Continuous.comp'`, `Continuous.comp_continuousOn`, `Continuous.const_add`, `Continuous.const_mul`, `Continuous.continuousOn`, `Continuous.eval_const`, `Continuous.fst`, `Continuous.fun_smul`, `Continuous.fun_sub`, `Continuous.inf`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousAt.continuousWithinAt`, `ContinuousOn.isOpen_inter_preimage`, `ContinuousOn.mono`, `ContinuousWithinAt.closure_le`, `ContinuousWithinAt.mono`, `EMetric.totallyBounded_iff`, `EMetric.totallyBounded_iff'`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `Ioo_mem_nhds`, `IsClosed.closure_eq`, `IsClosed.inter`, `IsClosed.preimage`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.totallyBounded`, `IsOpen.mem_nhds`, `LipschitzOnWith.to_restrict`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.projIcc`, `LipschitzWith.uniformEquicontinuous`, `Metric.closedBall_subset_closedBall`, `Metric.isBounded_iff_subset_closedBall`, `Metric.mem_closedBall`, `Metric.mem_eball`, `Set.Finite.totallyBounded`, `TotallyBounded.subset`, `UniformEquicontinuous.equicontinuous`, `continuousWithinAt_const`, `continuous_add`, `continuous_apply`, `continuous_const`, `continuous_fst`, `continuous_id'`, `continuous_pi`, `continuous_snd`, `continuous_subtype_val`, `dist_le_pi_dist`, `dist_nonneg`, `dist_pi_le_iff`, `interior_maximal`, `interior_subset`, `isClosed_Icc`, `isClosed_le`, `isClosed_setOfPred_lipschitzWith`, `isOpen_Ioi`, `isOpen_Ioo`, `isOpen_interior`, `isOpen_set_pi`

The proof also uses 639 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
