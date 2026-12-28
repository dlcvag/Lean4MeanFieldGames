---
note: "Projected-Aubry-Set-Compact"
lean_digest: "sha256:31719e9c547c786c012c5f92c340053ed2a9edabda09973098063ae88eaa1d01"
---

<!-- generated:start -->
# Proof of The projected Aubry set is nonempty and compact

The record of the Lean proof of [[Projected-Aubry-Set-Compact]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.projectedAubrySet_nonempty_compact`, in `PDEBase.HamiltonJacobi.AubrySet`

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
- [[Mathlib-Convex-On]]
- [[Periodic-Coercive-Hamiltonian]]
- [[Periodic-Lipschitz-Subsolutions]]
- [[Periodic-Metric-Subsolution]]
- [[Projected-Aubry-Set]]

### Used only in the proof

- [[Notation]]
- [[Admissible-Subsolution-Levels]]
- [[Coercive-Static-Hamiltonian]]
- [[Effective-Hamiltonian]]
- [[Frechet-Subgradient]]
- [[Frechet-Subdifferential]]
- [[Frechet-Supergradient]]
- [[Frechet-Superdifferential]]
- [[Mathlib-Has-Gradient-At]]
- [[Mathlib-Strong-Dual]]
- [[Metric-Subsolution-Function]]
- [[Maximal-Subsolution-With-Vertex]]

## Theorems used in the proof

- [[Static-Viscosity-Test-Function-Equivalence]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Effective-Hamiltonian-Characterization]]
- [[Effective-Hamiltonian-Inf-Sup]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Static-Viscosity-Supersolution-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (56): `AddSubgroup.mem_zmultiples_iff`, `Equiv.subRight_apply`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_congr`, `Finset.sum_const`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Int.one_le_abs`, `Right.add_pos_of_nonneg_of_pos`, `abs_le`, `abs_mul`, `abs_of_nonneg`, `abs_sub`, `add_assoc`, `add_mul`, `add_right_comm`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_eq_mul_one_div`, `div_one`, `div_pos`, `half_lt_self`, `half_pos`, `map_sum`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_one`, `mul_sub`, `neg_add_cancel_right`, `neg_add_rev`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_smul`, `neg_zero`, `nsmul_eq_mul`, `one_mul`, `one_ne_zero`, `one_pos`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_pos`, `sub_self`, `sub_zero`, `zero_add`
- Mathlib.Analysis (32): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ConvexOn.map_sum_le`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add_const`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sum`, `HasGradientAt.gradient`, `LinearIsometryEquiv.continuous`, `LipschitzWith.ae_differentiableAt`, `PiLp.ext`, `PiLp.norm_apply_le`, `contDiff_const`, `convex_univ`, `differentiableAt_comp_add_right`, `dist_eq_norm`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_add_const`, `fderiv_comp_add_right`, `hasGradientAt_iff_hasFDerivAt`, `isBounded_iff_forall_norm_le`, `norm_sub_le`, `toDual_gradient`
- Mathlib.Basic (3): `NNReal.coe_nonneg`, `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (28): `Finset.Nonempty.card_pos`, `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.not_nonempty_iff_eq_empty`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Nat.cast_one`, `Nat.cast_pos'`, `Nat.cast_zero`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.iUnion_empty`, `Set.iUnion_of_empty`, `Set.image_congr`, `Set.image_mono`, `Set.inter_subset_left`, `Set.mem_iUnion₂`, `Set.mem_image`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.not_nonempty_iff_eq_empty`, `Set.prod_mono`, `zsmul_eq_mul`
- Mathlib.GroupTheory (2): `QuotientAddGroup.eq`, `map_smul`
- Mathlib.Logic (1): `Equiv.injective`
- Mathlib.Order (30): `Eq.le`, `Filter.EventuallyEq.symm`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_all_finset`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `csSup_le`, `csSup_singleton`, `le_csSup`, `le_max_left`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_lt`
- Mathlib.Topology (79): `Continuous.add`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousLinearEquiv.continuous`, `Equiv.tsum_eq`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.elim_nhds_subcover`, `IsCompact.exists_isMinOn`, `IsCompact.image`, `IsCompact.inter_left`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsOpen.mem_nhds`, `LipschitzWith.continuous`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.eventually_nhds_iff`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.sphere_subset_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `TendstoUniformly.tendstoLocallyUniformly`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.sub`, `UniformContinuousOn.mono`, `continuous_const`, `continuous_const_add`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_pi`, `continuous_quotient_mk'`, `continuous_snd`, `continuous_sub_right`, `dist_add_right`, `dist_comm`, `dist_nonneg`, `dist_pos`, `dist_self`, `dist_sub_right`, `dist_triangle`, `eventually_nhdsWithin_iff`, `gt_mem_nhds`, `isCompact_sphere`, `isCompact_univ_pi`, `isOpen_iff_mem_nhds`, `isOpen_univ`, `isSeqClosed_iff_isClosed`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_sub_nhds_zero_iff`, `tsum_congr`, `tsum_eq_single`, `tsum_nonneg`, `tsum_zero`, `uniformContinuous_const`, `uniformContinuous_id`

The proof also uses 568 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
