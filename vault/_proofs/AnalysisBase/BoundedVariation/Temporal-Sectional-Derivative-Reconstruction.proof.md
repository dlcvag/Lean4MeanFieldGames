---
note: "Temporal-Sectional-Derivative-Reconstruction"
lean_digest: "sha256:c5f6c079dff50d0658b94d0a7bb881268758300e668903ca2ee91d9408975ee2"
---

<!-- generated:start -->
# Proof of Slicing a finite time derivative on the cylinder

The record of the Lean proof of [[Temporal-Sectional-Derivative-Reconstruction]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `AnalysisBase.BoundedVariation.temporal_sectional_reconstruction`, in `AnalysisBase.BoundedVariation.SectionalBridge`

## Prerequisites

### Used in the statement

- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-AE-Eq-Fun]]
- [[Mathlib-AE-Eq-Fun-Cast]]
- [[Mathlib-E-Lp-Norm]]
- [[Mathlib-Lp]]
- [[Mathlib-Measure-Prod]]
- [[Torus-Measure]]
- [[Cylinder-Measure]]
- [[Mathlib-Mem-Lp]]
- [[Smooth-Periodic-Function]]
- [[Cylinder-Test-Function]]
- [[Mathlib-Integrable]]
- [[Mathlib-Integral]]
- [[Mathlib-Lintegral]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-Continuous-Linear-Map-Lp-Pairing]]
- [[Mathlib-Mem-Lp-To-Lp]]

## Theorems used in the proof

- [[Integrated-Sectional-Variation]]
- [[Interval-Distributional-BV-And-Normalized-Representative]]
- [[Signed-Measure-Disintegration]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (32): `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_const_zero`, `Finset.sum_eq_zero_iff_of_nonpos`, `Finset.sum_sub_distrib`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`, `add_eq_zero_iff_eq_neg`, `add_mul`, `add_zero`, `eq_neg_of_add_eq_zero_left`, `inv_mul_cancel₀`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_one`, `mul_pos_of_neg_of_neg`, `neg_eq_zero`, `neg_inj`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `smul_eq_mul`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_mul`, `sub_nonpos`, `sub_self`, `sub_zero`, `zero_apply`, `zero_le`
- Mathlib.Analysis (41): `ContDiff.add`, `ContDiff.comp`, `ContDiff.continuous`, `ContDiff.continuous_deriv`, `ContDiff.continuous_deriv_one`, `ContDiff.differentiable`, `ContDiff.exp`, `ContDiff.fun_comp`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiff.sum`, `ContinuousLinearMap.flip_apply`, `DifferentiableAt.hasDerivAt`, `DifferentiableAt.hasFDerivAt`, `HasCompactSupport.deriv`, `HasCompactSupport.exists_bound_of_continuous`, `HasDerivAt.mul_const`, `HasDerivAt.prodMk`, `HasDerivAt.unique`, `HasFDerivAt.comp_hasDerivAt`, `PiLp.ext`, `Real.contDiff_cos`, `Real.cos_add_int_mul_two_pi`, `Real.cos_eq_one_iff`, `Real.cos_le_one`, `Real.cos_zero`, `Real.enorm_of_nonneg`, `Real.exp_injective`, `Real.exp_zero`, `Real.pi_pos`, `contDiff_const`, `contDiff_fst`, `contDiff_piLp_apply`, `contDiff_snd`, `enorm_zero`, `hasDerivAt_const`, `hasDerivAt_id`, `norm_mul`, `norm_nonneg`, `tsupport_deriv_subset`
- Mathlib.Basic (3): `ENNReal.HolderConjugate.one_le`, `ENNReal.ofReal_toReal`, `ENNReal.toReal_add`
- Mathlib.Data (13): `Fintype.card_fin`, `Nat.cast_one`, `Nat.cast_zero`, `Set.ext`, `Set.inter_subset_right`, `Set.mem_iUnion₂`, `Set.mem_inter_iff`, `Set.mem_prod`, `Set.mem_univ`, `Set.subset_univ`, `Set.univ_inter`, `Set.univ_prod`, `zsmul_eq_mul`
- Mathlib.MeasureTheory (134): `BoundedVariationOn.vectorMeasure_Iic`, `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.measurable`, `ContinuousLinearMap.lpPairing_eq_integral`, `HasCompactSupport.integral_Ioi_deriv_eq`, `Measurable.add`, `Measurable.aestronglyMeasurable`, `Measurable.comp`, `Measurable.const_mul`, `Measurable.div_const`, `Measurable.ennreal_ofReal`, `Measurable.ennreal_toReal`, `Measurable.fst`, `Measurable.mul`, `Measurable.stronglyMeasurable`, `Measurable.sub`, `MeasurableEquiv.symm_apply_apply`, `MeasurableSet.compl`, `MeasurableSet.inter`, `MeasurableSet.preimage`, `MeasurableSet.prod`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.ae_eq_mk`, `MeasureTheory.AEStronglyMeasurable.mul`, `MeasureTheory.AEStronglyMeasurable.stronglyMeasurable_mk`, `MeasureTheory.Integrable.aestronglyMeasurable`, `MeasureTheory.Integrable.bdd_mul`, `MeasureTheory.Integrable.coeFn_toL1`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.const_mul`, `MeasureTheory.Integrable.indicator`, `MeasureTheory.Integrable.integrableOn`, `MeasureTheory.Integrable.integral_prod_right`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_bdd`, `MeasureTheory.Integrable.mul_prod`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.prod_left_ae`, `MeasureTheory.Integrable.restrict`, `MeasureTheory.Integrable.sub`, `MeasureTheory.Measure.AbsolutelyContinuous.mk`, `MeasureTheory.Measure.add_apply`, `MeasureTheory.Measure.ae_ae_comm`, `MeasureTheory.Measure.ae_prod_iff_ae_ae`, `MeasureTheory.Measure.le_iff'`, `MeasureTheory.Measure.map_apply`, `MeasureTheory.Measure.measurable_of_measurable_coe`, `MeasureTheory.Measure.measure_univ_eq_zero`, `MeasureTheory.Measure.prod_prod`, `MeasureTheory.Measure.prod_restrict`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.Measure.toSignedMeasure.congr_simp`, `MeasureTheory.Measure.variation_toSignedMeasure`, `MeasureTheory.MemLp.coeFn_toLp`, `MeasureTheory.MemLp.mono_exponent`, `MeasureTheory.SignedMeasure.apply_eq_posPart_real_sub_negPart_real`, `MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition`, `MeasureTheory.SignedMeasure.totalVariation.eq_1`, `MeasureTheory.SignedMeasure.totalVariation_eq_variation`, `MeasureTheory.SimpleFunc.aestronglyMeasurable`, `MeasureTheory.SimpleFunc.exists_forall_norm_le`, `MeasureTheory.SimpleFunc.induction`, `MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure`, `MeasureTheory.SimpleFunc.norm_approxOn_zero_le`, `MeasureTheory.SimpleFunc.tendsto_approxOn`, `MeasureTheory.StronglyMeasurable.integral_prod_left'`, `MeasureTheory.StronglyMeasurable.measurable`, `MeasureTheory.VectorMeasure.Integrable.map`, `MeasureTheory.VectorMeasure.Integrable.sub_vectorMeasure`, `MeasureTheory.VectorMeasure.ext_of_generateFrom`, `MeasureTheory.VectorMeasure.integral_add_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_congr_ae`, `MeasureTheory.VectorMeasure.integral_fun_add`, `MeasureTheory.VectorMeasure.integral_fun_smul`, `MeasureTheory.VectorMeasure.integral_indicator`, `MeasureTheory.VectorMeasure.integral_indicator_const`, `MeasureTheory.VectorMeasure.integral_map`, `MeasureTheory.VectorMeasure.integral_sub_vectorMeasure`, `MeasureTheory.VectorMeasure.integral_toSignedMeasure`, `MeasureTheory.VectorMeasure.map_apply`, `MeasureTheory.VectorMeasure.norm_measure_le_variation`, `MeasureTheory.VectorMeasure.restrict_apply`, `MeasureTheory.VectorMeasure.restrict_apply_univ`, `MeasureTheory.VectorMeasure.tendsto_integral_of_dominated_convergence`, `MeasureTheory.VectorMeasure.variation_eq_zero`, `MeasureTheory.VectorMeasure.variation_map_le`, `MeasureTheory.VectorMeasure.variation_restrict`, `MeasureTheory.VectorMeasure.variation_zero`, `MeasureTheory.VectorMeasure.withDensity_apply`, `MeasureTheory.ae_ball_iff`, `MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite`, `MeasureTheory.ae_eq_refl`, `MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_polish`, `MeasureTheory.integrable_const`, `MeasureTheory.integrable_zero`, `MeasureTheory.integral_Ici_eq_integral_Ioi`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_indicator`, `MeasureTheory.integral_integral_swap`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_prod`, `MeasureTheory.integral_prod_symm`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_zero`, `MeasureTheory.isFiniteMeasure_restrict`, `MeasureTheory.isSeparable_of_sigmaFinite`, `MeasureTheory.lintegral_congr`, `MeasureTheory.lintegral_eq_zero_iff`, `MeasureTheory.measureReal_def`, `MeasureTheory.measureReal_mono`, `MeasureTheory.measureReal_nonneg`, `MeasureTheory.measure_mono_null`, `MeasureTheory.measure_ne_top`, `MeasureTheory.memLp_top_of_bound`, `MeasureTheory.setIntegral_const`, `MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero`, `MeasureTheory.setIntegral_measure_zero`, `MeasureTheory.withDensityᵥ_apply`, `Real.volume_real_Ioo_of_le`, `generateFrom_prod`, `isPiSystem_prod`, `measurableSet_Ici`, `measurableSet_Iic`, `measurableSet_Ioo`, `measurableSet_eq_fun`, `measurableSet_le`, `measurable_fst`, `measurable_prodMk_right`, `measurable_snd`, `measure_Ioo_lt_top`
- Mathlib.Order (22): `Filter.Eventually.of_forall`, `Filter.EventuallyEq.mul`, `Filter.EventuallyEq.symm`, `Filter.EventuallyEq.trans`, `Filter.Tendsto.congr'`, `Filter.eventually_le_atBot`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LT.lt.false`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `Set.mem_iUnion`, `iInf₂_le_of_le`, `le_antisymm`, `le_of_eq`, `le_of_not_gt`, `le_rfl`, `le_top`, `lt_of_le_of_lt`
- Mathlib.Probability (1): `ProbabilityTheory.Kernel.measurable_kernel_prodMk_left_of_finite`
- Mathlib.Topology (22): `AddCircle.coe_add`, `AddCircle.coe_eq_zero_iff`, `AddCircle.coe_sub`, `BoundedContinuousFunction.algebraMap_apply`, `ContinuousLinearMap.ext_ring`, `ContinuousWithinAt.rightLim_eq`, `Filter.Tendsto.limUnder_eq`, `Filter.Tendsto.mul_const`, `HasCompactSupport.of_compactSpace`, `Homeomorph.isOpenQuotientMap`, `IsClosed.closure_eq`, `IsOpenQuotientMap.comp`, `IsOpenQuotientMap.continuous_comp_iff`, `IsOpenQuotientMap.piMap`, `QuotientAddGroup.isOpenQuotientMap_mk`, `TopologicalSpace.isOpen_iUnion_countable`, `continuous_const`, `eVariationOn.eq_zero_iff`, `image_eq_zero_of_notMem_tsupport`, `isClosed_eq`, `tendsto_const_nhds`, `tendsto_nhds_unique`

The proof also uses 629 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
