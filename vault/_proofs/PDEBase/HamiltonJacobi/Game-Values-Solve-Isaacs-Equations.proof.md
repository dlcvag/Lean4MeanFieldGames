---
note: "Game-Values-Solve-Isaacs-Equations"
lean_digest: "sha256:dd3a8e7db3fbb3bf3a28e73538ca536797db1fd0bf3c3a349d3b04d200ab88ec"
---

<!-- generated:start -->
# Proof of The lower and upper values of a differential game solve the Isaacs equations

The record of the Lean proof of [[Game-Values-Solve-Isaacs-Equations]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.lowerGameValue_isViscositySolution`, in `PDEBase.HamiltonJacobi.IsaacsEquation`
- `PDEBase.HamiltonJacobi.upperGameValue_isViscositySolution`, in `PDEBase.HamiltonJacobi.IsaacsEquation`
- `PDEBase.HamiltonJacobi.lowerGameValue_unique`, in `PDEBase.HamiltonJacobi.IsaacsEquation`
- `PDEBase.HamiltonJacobi.upperGameValue_unique`, in `PDEBase.HamiltonJacobi.IsaacsEquation`

## Prerequisites

### Used in the statement

- [[Differential-Game-Data]]
- [[Differential-Game-Trajectory-Payoff]]
- [[Non-Anticipating-Strategy]]
- [[Differential-Game-Values]]
- [[Isaacs-Hamiltonians]]
- [[Mathlib-Strong-Dual]]
- [[Terminal-Viscosity-Solution]]

### Used only in the proof

- [[Notation]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Viscosity-Subsolution]]
- [[Viscosity-Supersolution]]

## Theorems used in the proof

- [[Controlled-ODE-Existence-Uniqueness]]
- [[Gronwall-Integral-Form]]
- [[Differential-Game-Values-Lipschitz]]
- [[Differential-Game-DPP]]
- [[Isaacs-Hamiltonians-Lipschitz]]
- [[Viscosity-Comparison-Cauchy]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (54): `Real.sInf_def`, `Set.mem_neg`, `abs_add_le`, `abs_le`, `abs_lt`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `abs_sub_comm`, `add_le_add`, `add_le_add_right`, `add_lt_add`, `add_nonneg`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_pos`, `le_abs_self`, `le_div_iff₀`, `le_mul_of_one_le_left`, `le_neg`, `map_add`, `map_neg`, `map_sub`, `mul_assoc`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_left_comm`, `mul_nonneg`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_le`, `neg_le_neg`, `neg_neg`, `neg_neg_of_pos`, `neg_sub_neg`, `neg_zero`, `one_ne_zero`, `sub_add_cancel`, `sub_eq_zero`, `sub_eq_zero_of_eq`, `sub_le_sub_right`, `sub_nonneg`, `sub_self`, `sub_sub_cancel`, `sub_zero`, `zero_add`, `zero_le_one`, `zero_sub`
- Mathlib.Analysis (43): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.neg`, `ContDiff.prodMk`, `ContDiff.sub`, `ContDiffOn.exists_lipschitzOnWith`, `Continuous.clm_apply`, `Continuous.inner`, `ContinuousOn.norm`, `DifferentiableAt.hasFDerivAt`, `HasDerivAt.const_add`, `HasDerivAt.deriv`, `HasDerivAt.prodMk`, `HasFDerivAt.comp`, `HasFDerivAt.comp_hasDerivAt`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.prodMk`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.norm_map`, `PiLp.ext`, `Real.exp_pos`, `Real.norm_eq_abs`, `contDiff_const`, `contDiff_fst`, `contDiff_snd`, `convex_closedBall`, `dist_eq_norm`, `enorm_ne_top`, `fderiv_fun_neg`, `hasDerivAt_id'`, `hasFDerivAt_const`, `hasFDerivAt_fst`, `hasFDerivAt_snd`, `inner_neg_right`, `norm_add_le`, `norm_le_zero_iff`, `norm_nonneg`, `norm_zero`, `real_inner_comm`
- Mathlib.Basic (2): `NNReal.coe_nonneg`, `Real.coe_toNNReal`
- Mathlib.Data (19): `Finset.induction_on`, `Finset.mem_insert`, `Finset.mem_insert_of_mem`, `Finset.mem_insert_self`, `Nat.cast_one`, `Nat.cast_zero`, `Set.EqOn.mono`, `Set.MapsTo.image_subset`, `Set.ext`, `Set.image_comp`, `Set.image_mono`, `Set.mem_iInter₂`, `Set.mem_iUnion₂`, `Set.mem_range`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.mk_mem_prod`, `Set.univ_inter`, `Set.univ_nonempty`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (49): `AEMeasurable.aestronglyMeasurable`, `AEMeasurable.prodMk`, `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`, `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`, `Continuous.measurable`, `ContinuousOn.aestronglyMeasurable`, `ContinuousOn.intervalIntegrable`, `IntervalIntegrable.add`, `IntervalIntegrable.ae_hasDerivAt_integral`, `IntervalIntegrable.comp_sub_right`, `IntervalIntegrable.congr_ae`, `IntervalIntegrable.mono_set`, `IntervalIntegrable.norm`, `IntervalIntegrable.sub`, `IsOpen.measurableSet`, `LipschitzOnWith.absolutelyContinuousOnInterval`, `Measurable.add`, `Measurable.aemeasurable`, `Measurable.comp`, `Measurable.comp_aemeasurable`, `Measurable.ite`, `Measurable.prodMk`, `MeasureTheory.AEStronglyMeasurable.aemeasurable`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Measure.restrict_apply`, `MeasureTheory.ae_restrict_iff'`, `MeasureTheory.integrableOn_empty`, `Real.volume_Ioc`, `intervalIntegrable_congr`, `intervalIntegrable_const`, `intervalIntegrable_iff_integrableOn_Ioc_of_le`, `intervalIntegral.integral_add`, `intervalIntegral.integral_comp_add_left`, `intervalIntegral.integral_comp_sub_right`, `intervalIntegral.integral_congr`, `intervalIntegral.integral_congr_ae`, `intervalIntegral.integral_const`, `intervalIntegral.integral_const_mul`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_neg`, `intervalIntegral.integral_same`, `intervalIntegral.integral_sub`, `intervalIntegral.norm_integral_le_integral_norm`, `intervalIntegral.norm_integral_le_of_norm_le_const`, `measurableSet_Ioc`, `measurableSet_uIoc`, `measurable_const`, `measurable_id`
- Mathlib.Order (53): `Filter.Eventually.and`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.EventuallyEq.eq_1`, `Filter.EventuallyEq.fun_comp`, `Filter.EventuallyEq.rfl`, `Filter.Tendsto.eventually`, `Filter.biInter_finset_mem`, `Filter.eventually_iff_exists_mem`, `Filter.mem_prod_iff`, `Filter.mp_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `Set.Icc_subset_Icc_right`, `Set.Ioc_eq_empty`, `Set.left_mem_uIcc`, `Set.mem_Ici`, `Set.mem_Ioo`, `Set.mem_iUnion`, `Set.uIcc_of_le`, `Set.uIcc_subset_uIcc`, `Set.uIoc_subset_uIcc`, `ciInf_le`, `ciSup_le`, `csInf_le`, `csInf_singleton`, `csSup_le`, `csSup_singleton`, `exists_lt_of_lt_ciSup`, `iInf_congr`, `iSup_congr`, `le_antisymm`, `le_ciInf`, `le_ciSup`, `le_csInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_refl`, `le_rfl`, `le_trans`, `lt_min`, `lt_of_le_of_lt`, `lt_of_not_ge`, `max_le`, `max_lt`, `min_le_left`, `min_le_right`, `not_le`, `not_lt`
- Mathlib.Topology (70): `Bornology.IsBounded.subset`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.fst`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.snd`, `Continuous.sub`, `ContinuousAt.eq_1`, `ContinuousAt.eventually_mem`, `ContinuousLinearMap.comp.congr_simp`, `ContinuousLinearMap.comp_apply`, `ContinuousLinearMap.ext`, `ContinuousLinearMap.neg_comp`, `ContinuousOn.comp`, `ContinuousOn.mono`, `ContinuousOn.mul`, `ContinuousOn.sub`, `Iio_mem_nhds`, `IsCompact.bddAbove`, `IsCompact.bddBelow`, `IsCompact.elim_finite_subcover`, `IsCompact.eventually_forall_of_forall_eventually`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsLocalMax.isLocalMaxOn`, `IsLocalMaxOn.isLocalMax`, `IsLocalMin.isLocalMinOn`, `IsLocalMinOn.isLocalMin`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzOnWith.comp`, `LipschitzOnWith.dist_le_mul`, `LipschitzOnWith.of_dist_le_mul`, `LipschitzOnWith.uniformContinuousOn`, `Metric.eventually_nhds_iff`, `Metric.isBounded_Icc`, `Metric.mem_closedBall`, `Metric.tendsto_nhds`, `Prod.dist_eq`, `Real.dist_eq`, `UniformContinuous.continuous`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `continuousOn_const`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `continuous_swap`, `interior_subset`, `isCompact_range`, `isCompact_univ`, `isOpen_Ioo`, `isOpen_interior`, `isOpen_lt`, `isOpen_univ`, `mem_interior_iff_mem_nhds`, `mem_nhds_prod_iff`, `mem_of_mem_nhds`, `nhds_prod_eq`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_snd`

The proof also uses 499 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
