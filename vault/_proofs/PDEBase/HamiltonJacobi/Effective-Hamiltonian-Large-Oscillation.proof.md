---
note: "Effective-Hamiltonian-Large-Oscillation"
lean_digest: "sha256:0a74a4dbbb4250453ae17026a38db91abe31aad50ed4891f6ea416ac8d4de8d6"
---

<!-- generated:start -->
# Proof of Effective Hamiltonian of a nonconvex one-well Hamiltonian when the potential oscillates enough

The record of the Lean proof of [[Effective-Hamiltonian-Large-Oscillation]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.effectiveHamiltonian_eq_max_of_large_oscillation`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`
- `PDEBase.HamiltonJacobi.quasiconvexOn_effectiveHamiltonian_of_large_oscillation`, in `PDEBase.HamiltonJacobi.EffectiveHamiltonianOneWell`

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

- Mathlib.Algebra (76): `Finset.sum_congr`, `Finset.sum_ite_eq'`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `MonoidWithZeroHom.map_ite_one_zero`, `Real.ringHom_apply`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_pos`, `abs_sub`, `abs_sub_comm`, `abs_zero`, `add_le_add`, `add_mul`, `add_neg_cancel`, `add_sub_right_comm`, `add_zero`, `div_lt_iff₀`, `div_one`, `div_pos`, `exists_nat_gt`, `half_lt_self`, `half_pos`, `ite_mul`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_add`, `map_neg`, `map_zero`, `mul_comm`, `mul_div_cancel₀`, `mul_ite`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_le_of_le_one_left`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_one_div`, `mul_pos`, `neg_apply`, `neg_eq_zero`, `neg_neg`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `one_smul`, `pow_one`, `smul_eq_mul`, `smul_neg`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_zero_of_eq`, `sub_le_self`, `sub_le_sub_right`, `sub_neg`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_self`, `sub_sub_cancel`, `sub_sub_cancel_left`, `sub_zero`, `zero_add`, `zero_apply`, `zero_le_one`, `zero_lt_one`, `zero_sub`
- Mathlib.Analysis (75): `ContDiff.add`, `ContDiff.comp`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ContDiff.mul`, `ContDiff.of_le`, `ContDiff.sub`, `ContDiffBump.contDiff_normed`, `ContDiffBump.hasCompactSupport_normed`, `ContDiffBump.integral_normed`, `ContDiffBump.nonneg_normed`, `ContDiffBump.support_normed_eq`, `ContinuousLinearMap.continuous₂`, `Convex.integral_mem`, `Differentiable.differentiableAt`, `DifferentiableAt.hasFDerivAt`, `Filter.hasBasis_cobounded_norm`, `HasCompactSupport.contDiff_convolution_left`, `HasCompactSupport.fderiv`, `HasCompactSupport.hasFDerivAt_convolution_left`, `HasFDerivAt.add`, `HasFDerivAt.comp`, `HasFDerivAt.congr_fderiv`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.sub`, `InnerProductSpace.toDual_symm_apply`, `LinearIsometryEquiv.continuous`, `LinearIsometryEquiv.norm_map`, `LipschitzWith.ae_differentiableAt`, `MeasureTheory.convolution_def`, `PiLp.ext`, `PiLp.inner_apply`, `PiLp.norm_apply_le`, `PiLp.single_apply`, `QuasiconcaveOn.monotone_comp`, `Real.norm_eq_abs`, `absorbent_nhds_zero`, `contDiff_const`, `contDiff_id`, `continuous_gauge`, `convex_univ`, `dist_eq_norm`, `dist_self_sub_left`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `eventually_cobounded_le_norm`, `fderiv_neg`, `gauge_add_le`, `gauge_eq_one_iff_mem_frontier`, `gauge_le_one_iff_mem_closure`, `gauge_lt_one_iff_mem_interior`, `gauge_neg`, `gauge_nonneg`, `gauge_smul_of_nonneg`, `gradient.eq_1`, `hasFDerivAt_const`, `hasFDerivAt_id`, `inner_neg_left`, `inner_zero_left`, `isBounded_iff_forall_norm_le`, `le_gauge_of_subset_closedBall`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_add_le`, `norm_fderiv_le_of_lipschitz`, `norm_mul`, `norm_neg`, `norm_nonneg`, `norm_smul`, `quasiconcaveOn_iff_min_le`, `quasiconvexOn_iff_le_max`, `tendsto_one_div_add_atTop_nhds_zero_nat`
- Mathlib.Basic (7): `ENNReal.ofReal_lt_top`, `ENNReal.ofReal_of_nonpos`, `ENNReal.ofReal_one`, `ENNReal.toReal_ofReal`, `ExistsUnique.exists`, `ExistsUnique.unique`, `NNReal.coe_nonneg`
- Mathlib.Data (19): `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Membership.mem.out`, `Nat.cast_nonneg'`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.ext_iff`, `Set.image_mono`, `Set.mem_image_of_mem`, `Set.mem_singleton`, `Set.mem_univ`, `Set.not_nonempty_iff_eq_empty`, `Set.prod_mono`, `eq_intCast`, `eq_natCast`
- Mathlib.Dynamics (1): `MeasureTheory.MeasurePreserving.quasiMeasurePreserving`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.MeasureTheory (44): `Continuous.aestronglyMeasurable`, `Continuous.integrable_of_hasCompactSupport`, `Continuous.locallyIntegrable`, `Continuous.measurable`, `ContinuousLinearMap.integral_apply`, `ContinuousLinearMap.integral_comp_comm`, `ENNReal.measurable_ofReal`, `Measurable.comp`, `MeasurableSet.univ`, `MeasureTheory.AEStronglyMeasurable.comp_measurePreserving`, `MeasureTheory.AEStronglyMeasurable.mono_ac`, `MeasureTheory.AEStronglyMeasurable.smul`, `MeasureTheory.Integrable.congr`, `MeasureTheory.Integrable.mono'`, `MeasureTheory.Integrable.mul_const`, `MeasureTheory.Integrable.norm`, `MeasureTheory.Integrable.of_bound`, `MeasureTheory.Integrable.sub`, `MeasureTheory.LocallyIntegrable.aestronglyMeasurable`, `MeasureTheory.Measure.AbsolutelyContinuous.ae_le`, `MeasureTheory.Measure.dense_of_ae`, `MeasureTheory.Measure.measurePreserving_sub_left`, `MeasureTheory.Measure.restrict_univ`, `MeasureTheory.QuasiMeasurePreserving.ae`, `MeasureTheory.ae_withDensity_iff`, `MeasureTheory.integral_congr_ae`, `MeasureTheory.integral_mono`, `MeasureTheory.integral_mul_const`, `MeasureTheory.integral_neg`, `MeasureTheory.integral_sub`, `MeasureTheory.integral_sub_left_eq_self`, `MeasureTheory.norm_integral_le_integral_norm`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal`, `MeasureTheory.withDensity_absolutelyContinuous`, `MeasureTheory.withDensity_apply`, `Monotone.intervalIntegrable`, `integral_withDensity_eq_integral_toReal_smul`, `intervalIntegrable_const`, `intervalIntegral.continuous_primitive`, `intervalIntegral.integral_comp_mul_left`, `intervalIntegral.integral_const`, `intervalIntegral.integral_interval_sub_left`, `intervalIntegral.integral_mono_on`, `intervalIntegral.integral_nonneg`
- Mathlib.Order (71): `BddAbove.mono`, `Eq.ge`, `Eq.le`, `Eq.subset`, `Filter.Eventually.mono`, `Filter.Eventually.of_forall`, `Filter.Frequently.of_forall`, `Filter.HasBasis.eventually_iff`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.Tendsto.eventually_le_atBot`, `Filter.eventuallyEq_iff_exists_mem`, `Filter.eventually_atTop`, `Filter.eventually_of_mem`, `Filter.mp_mem`, `Filter.tendsto_atBot`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LE.le.trans_eq`, `LE.le.trans_lt`, `LT.lt.le`, `LT.lt.ne'`, `LT.lt.trans_le`, `Set.mem_Ici`, `StrictMono.tendsto_atTop`, `ciInf_const`, `ciInf_le`, `ciSup_const`, `ciSup_le`, `csSup_le`, `csSup_le_csSup`, `isMaxOn_iff`, `isMinOn_iff`, `le_antisymm`, `le_ciSup`, `le_csSup`, `le_max_left`, `le_max_of_le_left`, `le_max_right`, `le_min`, `le_of_lt`, `le_of_not_gt`, `le_or_gt`, `le_refl`, `le_rfl`, `le_total`, `lt_max_of_lt_right`, `lt_min`, `lt_of_le_of_lt`, `lt_of_le_of_ne`, `lt_of_lt_of_le`, `lt_of_not_ge`, `lt_trichotomy`, `max_eq_left`, `max_eq_right`, `max_le`, `max_le_max`, `max_lt`, `max_lt_iff`, `max_self`, `min_eq_left`, `min_eq_right`, `min_le_left`, `min_le_min`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`
- Mathlib.Topology (109): `Bornology.IsBounded.bddAbove`, `Bornology.IsBounded.bddBelow`, `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Continuous.abs`, `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.mul`, `Continuous.neg`, `Continuous.prodMk`, `Continuous.sub`, `ContinuousAt.congr`, `ContinuousAt.inv₀`, `ContinuousAt.mul`, `ContinuousAt.sub`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousLinearMap.comp_id`, `ContinuousLinearMap.comp_neg`, `ContinuousLinearMap.ext`, `ContinuousOn.continuousAt`, `Dense.induction`, `Filter.Tendsto.add`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `HasCompactSupport.abs`, `HasCompactSupport.comp_homeomorph`, `HasCompactSupport.mono`, `HasCompactSupport.mul_right`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsClosed.inter`, `IsCompact.exists_isMaxOn`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.isBounded`, `IsCompact.of_isClosed_subset`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.interior_eq`, `IsOpen.mem_nhds`, `IsOpen.prod`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_subset_closedBall`, `Metric.closedBall_subset_closedBall`, `Metric.closure_ball_subset_closedBall`, `Metric.cobounded_eq_cocompact`, `Metric.continuousAt_iff`, `Metric.continuousOn_iff`, `Metric.isOpen_ball`, `Metric.mem_ball`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `Set.EqOn.closure`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.neg`, `UniformContinuous.prodMk`, `UniformContinuous.sub`, `UniformContinuous.uniformContinuousOn`, `UniformContinuousOn.comp`, `UniformContinuousOn.continuousOn`, `UniformContinuousOn.mono`, `continuousAt_id`, `continuous_const`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `dist_comm`, `dist_neg_neg`, `dist_nonneg`, `dist_self`, `dist_sub_right`, `frontier_empty`, `frontier_subset_closure`, `image_eq_zero_of_notMem_tsupport`, `intermediate_value_Icc'`, `isClosed_closure`, `isClosed_le`, `isClosed_tsupport`, `isCompact_univ_pi`, `isOpen_univ`, `le_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `tendsto_const_nhds`, `tendsto_sub_nhds_zero_iff`, `tsupport.eq_1`, `uniformContinuousOn_iff_restrict`, `uniformContinuous_add`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_snd`

The proof also uses 707 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
