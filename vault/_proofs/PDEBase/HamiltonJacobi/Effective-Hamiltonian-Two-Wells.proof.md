---
note: "Effective-Hamiltonian-Two-Wells"
lean_digest: "sha256:59d00088d5448c2b76ca07db4c10a9f68f8ae1887b90fe739b666e2a34db76fd"
---

<!-- generated:start -->
# Proof of Effective Hamiltonian of a radial Hamiltonian with two wells

The record of the Lean proof of [[Effective-Hamiltonian-Two-Wells]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_min_of_radial_twoWells`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells`
- `PDEBase.HamiltonJacobi.effectiveHamiltonian_neg_of_radial_twoWells`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianTwoWells`

## Prerequisites

### Used in the statement

- [[Frechet-Subdifferential-Within]]
- [[Frechet-Superdifferential-Within]]
- [[Static-Viscosity-Subsolution]]
- [[Static-Viscosity-Supersolution]]
- [[Static-Viscosity-Solution]]
- [[Cell-Solution]]
- [[Torus-Measure]]
- [[Smooth-Periodic-Function]]
- [[Cell-Constant]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Effective-Hamiltonian]]

### Used only in the proof

- [[Notation]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-AE-Strongly-Measurable]]
- [[Mathlib-Integral]]
- [[Mathlib-Convolution]]
- [[Mathlib-Integrable]]
- [[Mathlib-Lintegral]]
- [[Mathlib-Strong-Dual]]

## Theorems used in the proof

- [[Frechet-Differentials-Differentiability]]
- [[Cell-Constant-Uniqueness]]
- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Strict-Extrema-Stability]]
- [[Cell-Problem-Existence]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Inf-Sup]]
- [[Effective-Hamiltonian-Properties]]
- [[Lipschitz-Weak-Gradient]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Solution-Consistency]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (76): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_le`, `abs_max_sub_max_le_abs`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_pos`, `abs_sub`, `abs_sub_comm`, `abs_zero`, `add_le_add`, `add_mul`, `add_zero`, `div_le_div_of_nonneg_right`, `div_lt_div_of_pos_right`, `div_lt_iff₀`, `div_one`, `div_pos`, `exists_nat_gt`, `exists_nat_one_div_lt`, `half_lt_self`, `half_pos`, `ite_mul`, `map_neg`, `map_zero`, `mul_comm`, `mul_div_cancel₀`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_le_two`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_le_sub_right`, `sub_lt_sub_left`, `sub_nonneg`, `sub_nonpos`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_apply`, `zero_div`, `zero_le_one`, `zero_le_two`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (67): `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `Convex.integral_mem`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `Filter.hasBasis_cobounded_norm`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `LipschitzWith.ae_differentiableAt`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.norm_single`, `PiLp.single_apply`, `PiLp.single_eq_same`, `Real.norm_eq_abs`, `Real.norm_of_nonneg`, `closure_ball`, `contDiff_const`, `contDiff_id`, `continuous_norm`, `convex_univ`, `dist_eq_norm`, `dist_self_sub_left`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_neg`, `frontier_ball`, `gradient.eq_1`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_neg_left`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_fderiv_le_of_lipschitz`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `norm_zero`, `quasiconcaveOn_iff_min_le`, `quasiconvexOn_iff_le_max`, `tendsto_norm_cocompact_atTop`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (7): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_of_nonpos`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_nonneg`
- Mathlib.Data (18): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.ext_iff`, `Set.mem_singleton`, `Set.mem_union`, `Set.mem_univ`, `Set.prod_mono`, `StrictAntiOn.congr`, `StrictMonoOn.congr`, `eq_intCast`, `eq_natCast`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (36): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ENNReal.measurable_ofReal`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_withDensity_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `integral_withDensity_eq_integral_toReal_smul`
- Mathlib.Order (69): `Eq.ge`, `Eq.le`, `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.HasBasis.eventually_iff`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_ge_atTop`, `Filter.Tendsto.eventually_le_atBot`, `Filter.eventually_atTop`, `Filter.eventually_gt_atTop`, `Filter.mp_mem`, `Filter.tendsto_atBot_mono`, `Filter.tendsto_atTop_atBot`, `Filter.tendsto_atTop_atTop`, `Filter.tendsto_atTop_mono`, `Filter.tendsto_atTop_mono'`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.Ici_subset_Ici`, `Set.mem_Icc`, `Set.mem_Ici`, `StrictAntiOn.antitoneOn`, `StrictMono.tendsto_atTop`, `StrictMonoOn.monotoneOn`, `ciInf_const`, `ciInf_le`, `ciSup_const`, `ciSup_le`, `isMaxOn_iff`, `isMinOn_iff`, `le_antisymm`, `le_ciSup`, `le_max_left`, `le_max_of_le_right`, `le_max_right`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_irrefl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_or_eq_of_le`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_min_right`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`
- Mathlib.Topology (111): `Bornology.IsBounded.bddAbove`, `Bornology.IsBounded.bddBelow`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.div_const`, `Continuous.min`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.comp`, `ContinuousOn.congr`, `ContinuousOn.continuousAt`, `ContinuousOn.inf`, `ContinuousOn.mono`, `ContinuousOn.sub`, `ContinuousOn.sup`, `ContinuousOn.union_of_isClosed`, `Dense.induction`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.cobounded_eq_cocompact`, `Metric.continuousOn_iff`, `Metric.isBounded_ball`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.mem_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `Set.EqOn.closure`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.neg`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `continuousOn_const`, `continuousOn_univ`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `continuous_sub_right`, `dist_comm`, `dist_neg_neg`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `eq_of_forall_dist_le`, `image_eq_zero_of_notMem_tsupport`, `intermediate_value_Icc'`, `isClosed_Icc`, `isClosed_Ici`, `isClosed_le`, `isClosed_tsupport`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tsupport.eq_1`, `uniformContinuousOn_iff_restrict`, `uniformContinuous_add`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 678 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
