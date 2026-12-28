---
note: "Aubry-Set-Comparison"
lean_digest: "sha256:518fb75a187c414602f0c80cfd751aa1132cccee1d342c17e01c8cfbdecee8a7"
---

<!-- generated:start -->
# Proof of Comparison principle from the projected Aubry set

The record of the Lean proof of [[Aubry-Set-Comparison]], which the tools generate from the export. It has no prose: Lean's proof is the evidence.

## Lean

- `PDEBase.HamiltonJacobi.le_of_le_on_projectedAubrySet`, in `PDEBase.HamiltonJacobi.AubrySet`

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
- [[Strict-Extrema-Stability]]
- [[Frechet-Differentials-Differentiability]]
- [[Static-Classical-Solution-Is-Viscosity-Solution]]
- [[Static-Viscosity-Solution-Consistency]]
- [[Convex-Subsolution-Ae-Characterization]]
- [[Bounded-Supergradients-Lipschitz]]
- [[Static-Viscosity-Subsolution-Supremum]]
- [[Maximal-Subsolution-Lipschitz]]
- [[Static-Viscosity-Comparison-Lipschitz]]
- [[Static-Viscosity-Supersolution-Stability]]

## Theorems of Mathlib and TauCeti used directly

- Mathlib.Algebra (78): `Equiv.subRight_apply`, `Fin.sum_univ_two`, `Finset.abs_sum_le_sum_abs`, `Finset.sum_congr`, `Finset.sum_div`, `Finset.sum_ite_eq'`, `Finset.sum_le_sum`, `Finset.sum_mul`, `Finset.sum_sub_distrib`, `Int.ceil_lt_add_one`, `Int.le_ceil`, `Int.one_le_abs`, `Mathlib.Meta.Positivity.div_nonneg_of_nonneg_of_pos`, `Right.add_pos_of_nonneg_of_pos`, `abs_add_le`, `abs_div`, `abs_le`, `abs_mul`, `abs_neg`, `abs_nonneg`, `abs_of_nonneg`, `abs_of_pos`, `abs_sub`, `add_assoc`, `add_mul`, `add_nonneg`, `add_right_comm`, `add_sub_add_left_eq_sub`, `add_sub_cancel`, `add_sub_cancel_left`, `add_zero`, `div_le_iff₀`, `div_mul_cancel₀`, `div_nonneg`, `div_one`, `div_pos`, `div_self`, `half_lt_self`, `half_pos`, `inv_pow`, `le_abs_self`, `le_div_iff₀`, `le_of_forall_pos_le_add`, `map_sum`, `mul_comm`, `mul_le_mul_of_nonneg_left`, `mul_le_mul_of_nonneg_right`, `mul_lt_mul_of_pos_left`, `mul_neg`, `mul_nonneg`, `mul_nonneg_of_nonpos_of_nonpos`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_one`, `mul_pos`, `mul_sub`, `neg_eq_zero`, `neg_neg_of_pos`, `neg_zero`, `one_div`, `one_mul`, `one_ne_zero`, `one_pos`, `pow_lt_one₀`, `pow_pos`, `pow_zero`, `sub_add_cancel`, `sub_add_sub_cancel'`, `sub_eq_add_neg`, `sub_eq_zero_of_eq`, `sub_ne_zero`, `sub_nonneg`, `sub_nonpos`, `sub_pos`, `sub_pos_of_lt`, `sub_self`, `sub_zero`, `zero_add`, `zero_div`
- Mathlib.Analysis (45): `ContDiff.add`, `ContDiff.contDiffOn`, `ContDiff.continuous`, `ContDiff.continuous_fderiv`, `ContDiff.differentiable`, `ConvexOn.map_sum_le`, `DifferentiableAt.add_const`, `DifferentiableAt.congr_of_eventuallyEq`, `DifferentiableAt.hasFDerivAt`, `DifferentiableAt.hasGradientAt`, `Filter.EventuallyEq.fderiv_eq`, `HasFDerivAt.add_const`, `HasFDerivAt.const_mul`, `HasFDerivAt.fderiv`, `HasFDerivAt.fun_sum`, `HasGradientAt.gradient`, `LinearIsometryEquiv.continuous`, `LipschitzWith.ae_differentiableAt`, `PiLp.ext`, `PiLp.norm_apply_le`, `Real.norm_eq_abs`, `Summable.norm`, `Summable.of_norm_bounded`, `contDiff_const`, `convex_univ`, `differentiableAt_comp_add_right`, `dist_eq_norm`, `dist_sub_eq_dist_add_left`, `dist_sub_eq_dist_add_right`, `dist_zero_right`, `fderiv_add_const`, `fderiv_comp_add_right`, `fderiv_sub_const`, `gradient.congr_simp`, `hasGradientAt_iff_hasFDerivAt`, `isBounded_iff_forall_norm_le`, `mem_ball_zero_iff`, `mem_closedBall_zero_iff`, `norm_mul`, `norm_sub_le`, `norm_tsum_le_tsum_norm`, `summable_geometric_two`, `tendsto_pow_atTop_nhds_zero_of_lt_one`, `toDual_gradient`, `tsum_geometric_two`
- Mathlib.Basic (4): `NNReal.coe_nonneg`, `Real.coe_toNNReal`, `Real.le_coe_toNNReal`, `exists_exists_and_eq_and`
- Mathlib.Data (32): `Finset.inf'_le`, `Finset.lt_inf'_iff`, `Finset.mem_range`, `Finset.mem_univ`, `Int.cast_neg`, `Int.cast_one`, `Int.cast_sub`, `Int.cast_zero`, `Matrix.cons_val_fin_one`, `Nat.cast_one`, `Nat.cast_zero`, `Set.Countable.exists_eq_range`, `Set.Subset.antisymm`, `Set.Subset.refl`, `Set.disjoint_left`, `Set.disjoint_univ`, `Set.eq_univ_of_forall`, `Set.ext`, `Set.iUnion_congr_Prop`, `Set.image_congr`, `Set.mem_compl_iff`, `Set.mem_iUnion₂`, `Set.mem_image`, `Set.mem_range_self`, `Set.mem_singleton`, `Set.mem_singleton_iff`, `Set.mem_univ`, `Set.nonempty_iff_ne_empty`, `Set.notMem_empty`, `Set.preimage_mono`, `Set.prod_mono`, `Set.subset_iUnion`
- Mathlib.GroupTheory (1): `map_smul`
- Mathlib.LinearAlgebra (1): `Matrix.cons_val'`
- Mathlib.Logic (2): `Equiv.injective`, `Function.sometimes_spec`
- Mathlib.Order (47): `Disjoint.subset_compl_right`, `Eq.le`, `Filter.Eventually.mono`, `Filter.EventuallyEq.symm`, `Filter.Frequently.of_forall`, `Filter.Tendsto.comp`, `Filter.Tendsto.eventually`, `Filter.eventuallyEq_of_mem`, `Filter.eventually_all_finset`, `Filter.mem_of_superset`, `Filter.mp_mem`, `Filter.tendsto_add_atTop_iff_nat`, `Filter.tendsto_atTop`, `Filter.tendsto_id`, `Filter.univ_mem`, `Filter.univ_mem'`, `LE.le.trans`, `LT.lt.le`, `LT.lt.ne'`, `Monotone.directed_le`, `Set.mem_iUnion`, `StrictMono.tendsto_atTop`, `csSup_le`, `csSup_singleton`, `le_ciInf`, `le_csSup`, `le_max_left`, `le_max_right`, `le_of_eq`, `le_of_lt`, `le_of_not_gt`, `le_rfl`, `lt_min`, `lt_of_le_of_lt`, `lt_of_lt_of_le`, `lt_of_not_ge`, `max_eq_left`, `max_eq_right`, `max_le`, `max_lt_iff`, `min_le_left`, `min_le_right`, `ne_of_gt`, `not_le`, `not_lt`, `sup_of_le_left`, `sup_of_le_right`
- Mathlib.Topology (135): `Bornology.IsBounded.cthickening`, `Bornology.IsBounded.isCompact_closure`, `Bornology.IsBounded.subset`, `Bornology.IsBounded.subset_closedBall`, `Bornology.isBounded_compl_iff`, `Continuous.add`, `Continuous.closure_preimage_subset`, `Continuous.comp`, `Continuous.continuousAt`, `Continuous.continuousOn`, `Continuous.max`, `Continuous.mul`, `Continuous.prodMk`, `Continuous.sub`, `Continuous.tendsto`, `ContinuousAt.congr`, `ContinuousAt.tendsto`, `ContinuousLinearEquiv.continuous`, `ContinuousOn.continuousAt`, `Equiv.tsum_eq`, `Filter.EventuallyEq.eq_of_nhds`, `Filter.Tendsto.add`, `Filter.Tendsto.const_mul`, `Filter.Tendsto.prodMk_nhds`, `Filter.Tendsto.sub`, `HereditarilyLindelofSpace.isLindelof`, `Iio_mem_nhds`, `Ioi_mem_nhds`, `IsCompact.elim_directed_cover`, `IsCompact.exists_cthickening_subset_open`, `IsCompact.exists_isMinOn`, `IsCompact.exists_thickening_subset_open`, `IsCompact.image`, `IsCompact.inter_left`, `IsCompact.isBounded`, `IsCompact.prod`, `IsCompact.uniformContinuousOn_of_continuous`, `IsLindelof.elim_nhds_subcover`, `IsOpen.mem_nhds`, `IsOpen.preimage`, `IsOpen.prod`, `LipschitzWith.continuous`, `LipschitzWith.dist_le_mul`, `LipschitzWith.max_const`, `LipschitzWith.of_dist_le_mul`, `LipschitzWith.uniformContinuous`, `Metric.ball_mem_nhds`, `Metric.ball_subset_ball`, `Metric.ball_subset_closedBall`, `Metric.closure_thickening_subset_cthickening`, `Metric.cthickening_subset_thickening'`, `Metric.eventually_nhds_iff`, `Metric.infDist_nonneg`, `Metric.infDist_zero_of_mem`, `Metric.isBounded_closedBall`, `Metric.isClosed_closedBall`, `Metric.isOpen_ball`, `Metric.isOpen_iff`, `Metric.isOpen_thickening`, `Metric.lipschitz_infDist_pt`, `Metric.mem_ball`, `Metric.mem_ball_self`, `Metric.mem_closedBall`, `Metric.mem_sphere`, `Metric.mem_thickening_iff_infDist_lt`, `Metric.self_subset_thickening`, `Metric.sphere_subset_closedBall`, `Metric.tendstoUniformly_iff`, `Metric.thickening_subset_cthickening`, `Metric.uniformContinuousOn_iff`, `Prod.dist_eq`, `Real.dist_eq`, `Set.Nonempty.closure`, `Summable.congr`, `Summable.mul_left`, `Summable.mul_right`, `Summable.sub`, `Summable.sum_add_tsum_nat_add`, `Summable.tsum_le_tsum`, `Summable.tsum_sub`, `TendstoLocallyUniformly.continuous`, `TendstoLocallyUniformly.tendsto_comp`, `TendstoUniformly.tendstoLocallyUniformly`, `UniformContinuous.add`, `UniformContinuous.comp`, `UniformContinuous.comp_uniformContinuousOn`, `UniformContinuous.const_smul`, `UniformContinuous.sub`, `UniformContinuousOn.mono`, `closure_empty_iff`, `continuous_const`, `continuous_const_add`, `continuous_finsetSum`, `continuous_fst`, `continuous_id`, `continuous_iff_continuousAt`, `continuous_snd`, `continuous_sub_right`, `dist_add_right`, `dist_comm`, `dist_nonneg`, `dist_pos`, `dist_self`, `dist_sub_right`, `dist_triangle`, `eventually_nhdsWithin_iff`, `gt_mem_nhds`, `isClosed_le`, `isCompact_sphere`, `isCompact_univ_pi`, `isOpen_biUnion`, `isOpen_iUnion`, `isOpen_iff_mem_nhds`, `isOpen_univ`, `isSeqClosed_iff_isClosed`, `le_of_tendsto`, `lipschitzWith_iff_dist_le_mul`, `nhdsWithin_eq_nhds`, `nhdsWithin_le_nhds`, `subset_closure`, `summable_nat_add_iff`, `tendsto_const_nhds`, `tendsto_iff_dist_tendsto_zero`, `tendsto_sub_nhds_zero_iff`, `tsum_congr`, `tsum_eq_single`, `tsum_mul_left`, `tsum_mul_right`, `tsum_nonneg`, `tsum_zero`, `uniformContinuousOn_iff_restrict`, `uniformContinuous_const`, `uniformContinuous_fst`, `uniformContinuous_id`, `uniformContinuous_subtype_val`

The proof also uses 673 other declarations outside the project directly: definitions, instances, Lean's core, and the lemmas of tactics.
<!-- generated:end -->
